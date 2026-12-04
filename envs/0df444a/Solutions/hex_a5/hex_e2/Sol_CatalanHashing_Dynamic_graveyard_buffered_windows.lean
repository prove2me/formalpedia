-- Prove2me | solution 1 for CatalanHashing.Dynamic.graveyard_buffered_windows
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T11:06:48.172686+00:00
-- url     : https://prove2.me/submissions/f3e58ad1-5501-4e31-a551-654778e3474f

import Theorems.hex_ea.hex_61.Thm_CatalanHashing_Dynamic_graveyard_logical_scans

open CatalanHashing.Dynamic CatalanHashing.Dynamic.BufferedRows MeasureTheory
open scoped NNReal ENNReal

namespace BufferLayout

variable {M N w b : ℕ}

private def relocate (f : Fin M ↪ Fin N) : Prog M w b → Prog N w b
  | .read i k => .read (f i) fun c => relocate f (k c)
  | .write i c q => .write (f i) c (relocate f q)
  | .hash j x k => .hash j x fun u => relocate f (k u)
  | .halt ans g => .halt ans g

private def physical (f : Fin M ↪ Fin N) (D : Dictionary M w b) : Dictionary N w b :=
  ⟨fun op g => relocate f (D.prog op g)⟩

private theorem relocate_bound (f : Fin M ↪ Fin N) (q : Prog M w b) (B : ℕ)
    (h : q.GlobalBounded B) : (relocate f q).GlobalBounded B := by
  induction q with
  | read i k ih => exact fun c => ih c (h c)
  | write i c q ih => exact ih h
  | hash j x k ih => exact fun u => ih u (h u)
  | halt => exact h

private theorem exec_sim (f : Fin M ↪ Fin N) (q : Prog M w b) (ω : Omega w) (mem : Memory N w b) :
    let v := q.exec ω (mem ∘ f)
    let p := (relocate f q).exec ω mem
    p.ans = v.ans ∧ p.glob = v.glob ∧ p.mem ∘ f = v.mem ∧ p.touched = v.touched.map f := by
  induction q generalizing mem with
  | halt => simp [relocate, Prog.exec]
  | hash j x k ih => exact ih (ω (j,x)) mem
  | read i k ih =>
    obtain ⟨ha,hg,hm,ht⟩ := ih (mem (f i)) mem
    exact ⟨ha,hg,hm,by simp [relocate, Prog.exec, ht, Function.comp_apply]⟩
  | write i c q ih =>
    have pull : Function.update mem (f i) c ∘ f = Function.update (mem ∘ f) i c := by
      funext j
      by_cases h : j = i <;> simp [Function.update, h]
    obtain ⟨ha,hg,hm,ht⟩ := ih (Function.update mem (f i) c)
    simp only [pull] at ha hg hm ht
    exact ⟨ha,hg,hm,by simp [relocate, Prog.exec, ht]⟩

private theorem trace_sim (f : Fin M ↪ Fin N) (D : Dictionary M w b) (σ : List (Op w))
    (ω : Omega w) (mem : Memory N w b) (g : GlobalState w) :
    (physical f D).runFrom ω mem g σ = (traceFrom D ω (mem ∘ f) g σ).map
      (fun r => (r.1, cyclicSpan N (r.2.map f))) := by
  induction σ generalizing mem g with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨ha,hg,hm,ht⟩ := exec_sim f (D.prog op g) ω mem
    simp only [physical] at ih
    simp only [Dictionary.runFrom, physical, traceFrom, List.map_cons]
    rw [ha, ht, ih, hm, hg]

private theorem logical_trace (D : Dictionary M w b) (σ : List (Op w)) (ω : Omega w)
    (mem : Memory M w b) (g : GlobalState w) :
    D.runFrom ω mem g σ = (traceFrom D ω mem g σ).map (fun r => (r.1,cyclicSpan M r.2)) := by
  induction σ generalizing mem g with
  | nil => rfl
  | cons op ops ih => simp [Dictionary.runFrom, traceFrom, ih]

private theorem sim_obs (f : Fin M ↪ Fin N) (D : Dictionary M w b) (σ : List (Op w))
    (ω : Omega w) (i : Fin σ.length) :
    (((physical f D).run ω σ)[i.val]?).map Prod.fst = ((D.run ω σ)[i.val]?).map Prod.fst ∧
    (physical f D).scanAt σ ω i = cyclicSpan N ((touchedAt D σ ω i).map f) := by
  have init : initialMemory N w b ∘ f = initialMemory M w b := rfl
  simp only [Dictionary.scanAt, Dictionary.run, trace_sim, logical_trace D, init,
    touchedAt, List.getElem?_map]
  cases (traceFrom D ω (initialMemory M w b) [] σ)[i.val]? <;> simp [cyclicSpan]

private def stretch (M N x : ℕ) := x*N/M

private theorem layout {M N : ℕ} (hm : 0 < M) (hlo : M ≤ N) :
    StrictMono (stretch M N) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := Nat.div_le_div_right (c := M) (Nat.add_le_add_left hlo (i*N))
  simpa [stretch, Nat.succ_mul, Nat.add_div_right _ hm] using (show i*N/M+1 ≤ (i*N+N)/M by
    simpa [Nat.add_div_right _ hm] using h)

private def embedding {M N : ℕ} (hm : 0 < M) (hlo : M ≤ N) : Fin M ↪ Fin N where
  toFun x := ⟨stretch M N x.val, by
    have h := layout hm hlo x.isLt
    simpa [stretch, Nat.mul_div_cancel_left _ hm] using h⟩
  inj' := fun _ _ eq => Fin.ext ((layout hm hlo).injective (congrArg Fin.val eq))

private theorem stretch_mod (hm : 0 < M) (v : ℕ) :
    stretch M N (v%M) % N = stretch M N v % N := by
  have eq : v*N = (v%M)*N + M*((v/M)*N) := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]
  simp [stretch, eq, Nat.add_mul_div_left _ _ hm, Nat.add_mod]

private theorem stretch_dist (hm : 0 < M) (hi : N ≤ 2*M) (x d : ℕ) :
    stretch M N (x+d) ≤ stretch M N x + 2*d := by
  have hh : (x+d)*N ≤ x*N + M*(2*d) := by nlinarith [Nat.mul_le_mul_left d hi]
  simpa [stretch, Nat.add_mul_div_left _ _ hm] using (Nat.div_le_div_right (c := M) hh)

private theorem main_row {S : ℕ} (t : ℕ) :
    mainPos S t = (t/S)*(S+4) + t%S := by
  have h := Nat.div_add_mod t S
  unfold mainPos
  nlinarith only [h]

private theorem main_dist {S : ℕ} (hS : 0 < S) (t d : ℕ) :
    mainPos S (t+d) ≤ mainPos S t + 5*d := by
  have hmul : d ≤ S*d := by simpa using Nat.mul_le_mul_right d hS
  have hd := Nat.div_le_div_right (c := S) (Nat.add_le_add_left hmul t)
  rw [Nat.add_mul_div_left _ _ hS] at hd
  simp only [mainPos]
  omega

private theorem forward_mod {s z : ℕ} (hs : s < N) (hz : s ≤ z) :
    (z%N + N - s)%N = (z-s)%N := by
  have a : z%N + N - s = z%N + (N-s) := by omega
  have b : z+(N-s) = (z-s)+N := by omega
  rw [a, Nat.mod_add_mod, b, Nat.add_mod_right]

private theorem span_le {G S : ℕ} (hS : 0 < S) (hm : 0 < slots G S)
    (hlo : slots G S ≤ N) (hi : N ≤ 2*slots G S) (t a u : ℕ) (ht : t < G*S)
    (X : Finset (Fin (slots G S))) (cover : Covered G S t a u X) :
    cyclicSpan N (X.map (embedding hm hlo)) ≤ 2*(5*(a+1)+(S+4)*(u+1))+1 := by
  let m := slots G S
  have hg : t / S < G := (Nat.div_lt_iff_lt_mul hS).mpr ht
  have hoff := Nat.mod_lt t hS
  have hhome : mainPos S t < m := by
    rw [main_row]
    change _ < G*(S+4)
    have h := Nat.mul_le_mul_right (S+4) (show t/S + 1 ≤ G from hg)
    rw [Nat.add_mul] at h
    omega
  let base := stretch m N (mainPos S t)
  have hb : base < N := (embedding hm hlo ⟨_,hhome⟩).isLt
  unfold cyclicSpan
  split
  · exact Nat.zero_le _
  · apply Nat.sInf_le
    refine ⟨⟨base,hb⟩, ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    have forward (v : ℕ) (he : x.val = v % m) (lo : mainPos S t ≤ v)
        (dist : v ≤ mainPos S t + (5*(a+1)+(S+4)*(u+1))) :
        ((embedding hm hlo x).val + N - base)%N < 2*(5*(a+1)+(S+4)*(u+1))+1 := by
      have hval : (embedding hm hlo x).val = stretch m N v % N := by
        rw [← stretch_mod hm v, ← he]
        exact (Nat.mod_eq_of_lt (embedding hm hlo x).isLt).symm
      have hz := (layout hm hlo).monotone lo
      have hz' := ((layout hm hlo).monotone dist).trans (stretch_dist hm hi _ _)
      rw [hval, forward_mod hb hz]
      apply lt_of_le_of_lt (Nat.mod_le _ _)
      change stretch (slots G S) N v - stretch (slots G S) N (mainPos S t) < _
      omega
    rcases cover x hx with ⟨d,hd,he⟩ | ⟨d,hd,c,he⟩
    · apply forward _ he
      · exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_left 4
          (Nat.div_le_div_right (Nat.le_add_right t d)))
      · have h := main_dist hS t d
        omega
    · apply forward _ he
      · rw [main_row]
        simp only [sidePos, Nat.add_mul (t/S) d]
        omega
      · rw [main_row]
        simp only [sidePos, Nat.add_mul (t/S) d]
        have hc := c.isLt
        have hh := Nat.mul_le_mul_right (S+4) (show d+1 ≤ u+1 by omega)
        rw [Nat.add_mul d, Nat.mul_comm (u+1)] at hh
        simp only [Nat.one_mul] at hh
        omega

private theorem dimensions {ε : ℝ} {L : ℕ} (hL : 4096 ≤ L) (he : 0 < ε)
    (half : ε < 1/2) (large : (L : ℝ) < ε*N) :
    let T := ⌈ε*N/L⌉₊
    ∃ G S : ℕ, (∃ k : ℕ, G = 2^k) ∧ 0 < S ∧ 64*T ≤ G ∧ G ≤ 128*T ∧
      0 < slots G S ∧ slots G S ≤ N ∧ N ≤ 2*slots G S ∧
      (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ) ∧ S+4 ≤ L*⌈1/ε⌉₊ := by
  let T := ⌈ε*N/L⌉₊
  have hLr : (4096 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp : (0 : ℝ) < L := by linarith
  have hr : (1 : ℝ) < ε*N/L := (lt_div_iff₀ hLp).mpr (by simpa using large)
  have ht : 0 < T := Nat.ceil_pos.mpr (by linarith)
  let k := Nat.log 2 (64*T) + 1
  let G := 2 ^ k
  have low : 64*T ≤ G := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have high : G ≤ 128*T := by
    have h := Nat.pow_log_le_self 2 (show 64*T ≠ 0 by omega)
    dsimp [G,k]
    rw [pow_succ]
    omega
  have hG : 0 < G := by positivity
  have cap : 16*(G : ℝ) ≤ ε*N := by
    have c : (T : ℝ) < ε*N/L + 1 := Nat.ceil_lt_add_one (by linarith)
    have t : (T : ℝ)*L ≤ 2*(ε*N) := (le_div_iff₀ hLp).mp (by
      rw [mul_div_assoc]; linarith)
    have upper : (G : ℝ) ≤ 128*T := by exact_mod_cast high
    nlinarith only [upper,t,mul_nonneg (Nat.cast_nonneg T : (0:ℝ) ≤ T) (sub_nonneg.mpr hLr)]
  have size : 5*G ≤ N := by
    have h : (5 : ℝ)*G ≤ N := by
      nlinarith [mul_nonneg (show 0 ≤ 1-ε by linarith) (Nat.cast_nonneg N : (0:ℝ) ≤ N),
        (Nat.cast_nonneg G : (0:ℝ) ≤ G)]
    exact_mod_cast h
  let S := N/G-4
  have hp : 5 ≤ N/G := (Nat.le_div_iff_mul_le hG).mpr size
  have hs : 0 < S := by dsimp [S]; omega
  have heq : S+4 = N/G := by dsimp [S]; omega
  have packedSize : slots G S + N%G = N := by
    simpa [slots,heq] using Nat.div_add_mod N G
  have pieces : slots G S = G*S + 4*G := by unfold slots; ring
  have rem := Nat.mod_lt N hG
  have mainCap : N ≤ G*S + 5*G := by omega
  have mainLe : G*S ≤ N := by omega
  have hmain : (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ) := by
    have h₁ : (N : ℝ) ≤ (G*S : ℕ) + 5*(G : ℝ) := by exact_mod_cast mainCap
    have h₂ : ((G*S : ℕ) : ℝ) ≤ N := by exact_mod_cast mainLe
    nlinarith only [cap,h₁,mul_nonneg he.le (sub_nonneg.mpr h₂),(Nat.cast_nonneg G : (0:ℝ) ≤ G)]
  have stride : S+4 ≤ L*⌈1/ε⌉₊ := by
    have tc := (div_le_iff₀ hLp).mp (Nat.le_ceil (ε*N/L))
    have tg : (T : ℝ) ≤ G := by exact_mod_cast (show T ≤ G by omega)
    have εN : ε*N ≤ (G : ℝ)*L := tc.trans (mul_le_mul_of_nonneg_right tg hLp.le)
    have inv := (div_le_iff₀ he).mp (Nat.le_ceil (1/ε))
    have nn : (N : ℝ) ≤ ((L*⌈1/ε⌉₊)*G : ℕ) := by
      push_cast
      calc
        (N : ℝ) ≤ N*((⌈1/ε⌉₊:ℕ)*ε) := by simpa using mul_le_mul_of_nonneg_left inv (Nat.cast_nonneg N)
        _ = (ε*N)*⌈1/ε⌉₊ := by ring
        _ ≤ ((G:ℝ)*L)*⌈1/ε⌉₊ := mul_le_mul_of_nonneg_right εN (by positivity)
        _ = _ := by ring
    have bound : N ≤ (L*⌈1/ε⌉₊)*G := by exact_mod_cast nn
    rw [heq]
    exact (Nat.div_le_div_right bound).trans_eq (Nat.mul_div_cancel _ hG)
  refine ⟨G,S,⟨k,rfl⟩,hs,low,high,?_,by omega,?_,hmain,stride⟩
  · unfold slots; positivity
  · have : G ≤ slots G S := by simpa [slots] using (Nat.mul_le_mul_left G (show 1 ≤ S+4 by omega))
    omega

private theorem cost_factor (L H S a u : ℕ) (stride : S+4 ≤ L*H) :
    2*(5*(a+1)+(S+4)*(u+1))+1 ≤ (2*(L+5)+1)*(a+1+H*(u+1)) := by
  calc
    _ ≤ 2*(5*(a+1)+(L*H)*(u+1))+1 := by gcongr
    _ ≤ _ := by ring_nf; omega

private theorem physical_measurable (f : Fin M ↪ Fin N) (D : Dictionary M w b)
    (σ : List (Op w)) (i : Fin σ.length)
    (h : ∀ B, MeasurableSet {ω | touchedAt D σ ω i = B}) :
    Measurable (fun ω => ((physical f D).scanAt σ ω i : ℝ≥0∞)) := by
  intro V _
  have eq : (fun ω => ((physical f D).scanAt σ ω i : ℝ≥0∞)) ⁻¹' V =
      ⋃ B : Finset (Fin M), ⋃ (_ : (cyclicSpan N (B.map f) : ℝ≥0∞) ∈ V),
        {ω | touchedAt D σ ω i = B} := by
    ext ω
    simp [Set.mem_preimage, (sim_obs f D σ ω i).2]
  rw [eq]
  exact MeasurableSet.iUnion fun B => MeasurableSet.iUnion fun _ => h B

end BufferLayout

open BufferLayout

theorem solution :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg : ℕ, 0 < L ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → (L : ℝ) < ε * N →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
        ∃ D : Dictionary N w (b+2), D.GlobalBounded (globalAllowance N cg) ∧
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ i : Fin σ.length, Measurable (fun ω => (D.scanAt σ ω i : ℝ≥0∞))) ∧
            (∀ᵐ ω ∂(omegaMeasure w), D.Correct σ ω) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε * N / L⌉₊ σ e
              (∑ i ∈ I, σ[i].rebuildWords) < ⌈ε * N / L⌉₊ →
              (∫⁻ ω, ∑ i ∈ I, (D.scanAt σ ω i : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by
  intro δ hδ
  obtain ⟨A,L,cw,b,cg,hL,build⟩ := graveyard_logical_scans δ hδ
  let K := 2*(L+5)+1
  refine ⟨(K : ℝ≥0)*A,L,cw,b,cg,by omega,?_⟩
  intro N hN ε he half large w hw
  obtain ⟨G,S,pow2,hS,low,high,hm,hlo,hi,cap,stride⟩ := dimensions hL he half large
  obtain ⟨D,hspace,run⟩ := build N hN ε he half large w hw G S pow2 hS low high hlo cap
  let f := embedding hm hlo
  refine ⟨physical f D, fun op g hg => relocate_bound f _ _ (hspace op g hg), ?_⟩
  intro σ hv
  obtain ⟨hsets,hcorrect,windows⟩ := run σ hv
  refine ⟨fun i => physical_measurable f D σ i (hsets i), ?_, ?_⟩
  · filter_upwards [hcorrect] with ω ok
    intro i bound k query
    exact ((sim_obs f D σ ω ⟨i,bound⟩).1).trans (ok i bound k query)
  · intro e I volume
    obtain ⟨a,u,covers,estimate⟩ := windows e ((Nat.mul_le_mul_left 64 (Nat.le_of_lt volume)).trans low)
    let weight (i : Fin σ.length) (ω : Omega w) := a i ω+1+⌈1/ε⌉₊*(u i ω+1)
    have point : ∀ᵐ ω ∂(omegaMeasure w),
        (∑ i ∈ I, ((physical f D).scanAt σ ω i : ℝ≥0∞)) ≤
        (K : ℝ≥0∞) * ∑ i ∈ I, (weight i ω : ℝ≥0∞) := by
      filter_upwards [covers] with ω cover
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i mem
      obtain ⟨t,ht,hcov⟩ := cover i mem
      have hs := span_le hS hm hlo hi t (a i ω) (u i ω) ht _ hcov
      have bound : (physical f D).scanAt σ ω i ≤ K * weight i ω := by
        rw [(sim_obs f D σ ω i).2]
        exact hs.trans (cost_factor L _ S _ _ stride)
      exact_mod_cast bound
    calc
      _ ≤ ∫⁻ ω, (K : ℝ≥0∞) * ∑ i ∈ I, (weight i ω : ℝ≥0∞) ∂(omegaMeasure w) :=
        lintegral_mono_ae point
      _ = (K : ℝ≥0∞) * ∫⁻ ω, ∑ i ∈ I, (weight i ω : ℝ≥0∞) ∂(omegaMeasure w) :=
        lintegral_const_mul' _ _ (by simp)
      _ ≤ (K : ℝ≥0∞) * ((A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i])) :=
        mul_le_mul_of_nonneg_left estimate bot_le
      _ = _ := by simp [mul_assoc]
