-- Prove2me | solution 1 for DynApproxIdx.Main.compile_fifo_with_retirement
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:45:08.817986+00:00
-- url     : https://prove2.me/submissions/86d706a5-5784-41e8-bcbb-94496d8ad162
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_06.hex_93.Thm_DynApproxIdx_Main_fifo_banked_driver
import Theorems.hex_91.hex_78.Thm_DynBrooks_lower_sparse_bank_program
import Theorems.hex_2f.hex_f8.Thm_DynBrooks_banked_source_data_correct
import Theorems.hex_9d.hex_62.Thm_DynApproxIdx_Main_replay_arena_address_capacity
import Theorems.hex_ba.hex_dd.Thm_DynApproxIdx_Main_unsigned_compare_ram_block

open DynBrooks DynApproxIdx.Main

private theorem peakFold (xs : List ℕ) (a b : ℕ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

private theorem sizeRange (k : ℕ) (hk : 1 ≤ k) (σ : List Op) (i : ℕ) (hi : i ≤ σ.length) :
    2 ≤ nAt k σ i ∧ nAt k σ i ≤ maxLen k σ := by
  have h := (peakFold _ _ _).mp (show maxLen k σ ≤ maxLen k σ from le_rfl)
  have he : 2 ≤ 2^k := by
    calc 2 = 2^(1:ℕ) := by norm_num
         _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  cases i with
  | zero => exact ⟨he,h.1⟩
  | succ i =>
    exact ⟨he.trans (le_max_right _ _), max_le (h.2 _ (List.mem_map.mpr
      ⟨i,List.mem_range.mpr (by omega),rfl⟩)) h.1⟩

private theorem heightCharge (a n : ℕ) (hn : 2 ≤ n) :
    1 ≤ Real.logb 2 n ∧ ((a*Nat.clog 2 n : ℕ) : ℝ)+1 ≤ (2*(a:ℝ)+1)*Real.logb 2 n := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ Real.logb 2 n := by
    simpa using Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num : (0:ℝ)<2) hnR
  have hc : Nat.clog 2 n ≤ Nat.log 2 n+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have hcR : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ)+1 := by exact_mod_cast hc
  have hlu : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
  have huc : (Nat.clog 2 n : ℝ) ≤ 2*Real.logb 2 n := by linarith
  refine ⟨hL,?_⟩
  push_cast
  linarith only [mul_le_mul_of_nonneg_left huc (Nat.cast_nonneg (α:=ℝ) a), hL]

private theorem jobSpaceNonneg {R : Program} {w k s : ℕ} {η : ℕ → BitVec w} {τ : List Op}
    {I J S : ℝ} (h : ReplayJobBounds R η k s τ I J S) : 0 ≤ S := by
  obtain ⟨m,_,hm⟩ := h.2.2 0 (Nat.zero_le _) (initConfig w [k,s]) rfl 0 (by simp)
  exact (Nat.cast_nonneg _).trans hm

private theorem enlarge {w j : ℕ} {P : Program} {ω : ℕ → BitVec w}
    {inp : List ℕ} {ops : List (List ℕ)} {T S T' S' : ℝ} (hT : T ≤ T') (hS : S ≤ S')
    (h : WithinBounds P ω inp ops j T S) : WithinBounds P ω inp ops j T' S' := by
  obtain ⟨st,hs,⟨m,hm,ht⟩,hmem⟩ := h
  refine ⟨st,hs,⟨m,hm,ht.trans hT⟩,?_⟩
  intro a ha
  obtain ⟨u,hu,hbound⟩ := hmem a ha
  exact ⟨u,hu,hbound.trans hS⟩

private theorem absorbCharges (C D F L h X Y : ℝ) (p : ℕ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : 1 ≤ F) (hL : 1 ≤ L) (hh : 0 ≤ h) (hh' : h ≤ F*L) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    C*h^2*(1+D*L^p*X) ≤ (C*F^2*(1+D))*L^(p+2)*X ∧
    C*(1+D*Y) ≤ (C*F^2*(1+D))*L^(p+2)*Y := by
  have hLp := one_le_pow₀ (n:=p) hL
  have hXp : 1 ≤ L^p*X := one_le_mul_of_one_le_of_one_le hLp hX
  have h1 : 1+D*L^p*X ≤ (1+D)*L^p*X := by linarith only [hXp]
  have hY' : 1+D*Y ≤ (1+D)*Y := by linarith only [hY]
  constructor
  · calc
      C*h^2*(1+D*L^p*X) ≤ C*(F*L)^2*((1+D)*L^p*X) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hh' 2) hC
        · exact h1
        · positivity
        · positivity
      _ = _ := by rw [pow_add]; ring
  · calc
      C*(1+D*Y) ≤ C*((1+D)*Y) := mul_le_mul_of_nonneg_left hY' hC
      _ ≤ C*((1+D)*Y)*(F^2*L^(p+2)) := by
        apply le_mul_of_one_le_right (by positivity)
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hF) (one_le_pow₀ hL)
      _ = _ := by ring

theorem solution (c₀ : ℝ) (e₀ cap : ℕ) (hc₀ : 1 < c₀)
    (herase : EraseBlockSpec)
    (hflush : ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ u ≤ σ.length,
      let q := phaseLength (prefixSize k σ u)
      replayQueues k σ u cap q = (copyScript k σ u (u+q) q,[])) :
    ∃ p : ℕ, ∀ (K : ℝ) (d : ℕ) (R : DynBrooks.Program), 0 < K →
    (∀ k : ℕ, 1 ≤ k → ∀ s τ, RestrictedSeq k s τ → ∀ v : ℕ,
      d * Nat.clog 2 (s + maxLen k τ + maxWord τ + 3) ≤ v →
      ∀ (η : ℕ → BitVec v) (i : ℕ), i ≤ τ.length → ∀ state,
      opStart R η [k,s] (τ.map Op.words) i = some state → ∀ a : ℕ,
      (a : ℕ∞) ≤ DynBrooks.time R η state →
      LeReal (usedCells (DynBrooks.run R η state a)) (K * s * scaleWork c₀ e₀ k s)) →
    ∃ (P : DynBrooks.Program) (C H : ℝ) (cw : ℕ), 0 ≤ C ∧ 0 ≤ H ∧
      ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ →
      ∀ w : ℕ, cw * widthReq k σ ≤ w → ∀ j ≤ σ.length,
      let A := liveScript k σ j
      let B := backgroundScript k σ j
      let s := prefixSize k σ A.start
      let t := prefixSize k σ B.start
      let b := retiringScale k σ B.start
      let q := phaseLength t
      let round := j-1-B.start
      ScriptAdmissible k σ d w (j-1) A → ScriptAdmissible k σ d w (j-1) B →
      ∃ g : DynBrooks.CoinDemand w, DynBrooks.FreshDemand g ∧
        ∀ ω v, DynBrooks.DemandMatches g ω v →
          (∀ i κ pat out, j = i+1 → σ[i]? = some (.qry κ pat) →
            opOutput P ω [k] (σ.map Op.words) j = some out →
            opOutput R (laneWords A.tag v) [k,s] (A.history.map Op.words) A.history.length = some out) ∧
          (lanesFinish R k d w v →
            (∃ n, DynBrooks.demandAt g ω n = none) ∧
            ∃ m : ℕ, (m : ℝ) ≤ H*(1+b+K*b*scaleWork c₀ e₀ k b) ∧
            ∀ U V Q S T : ℝ, K ≤ U → K ≤ V → 0 ≤ Q →
              ReplayJobBounds R (laneWords A.tag v) k s A.history (K*s) U S →
              ReplayJobBounds R (laneWords B.tag v) k t B.history (K*t) V T →
              (∀ i κ pat, j = i+1 → σ[i]? = some (.qry κ pat) →
                LeReal (opTime R (laneWords A.tag v) [k,s] (A.history.map Op.words) A.history.length) (U+Q)) →
              WithinBounds P ω [k] (σ.map Op.words) j
                (C * logN k σ j ^ p * (1 + (if j=0 then (2:ℝ)^k else 1)*(U+V) + Q +
                  ((sweptSlots m q (round+1) - sweptSlots m q round : ℕ) : ℝ)))
                (C * logN k σ j ^ p * (1 + (nAt k σ j : ℝ) + S + T + ((m-sweptSlots m q round : ℕ) : ℝ)))) := by
  obtain ⟨p,hprogram⟩ := fifo_banked_driver c₀ e₀ cap hc₀ banked_source_data_correct hflush
  refine ⟨p+2,?_⟩
  intro K d R hK hspace
  obtain ⟨L,D,H,cwl,hdirect,hD,hH,hL⟩ := hprogram K d R hK hspace
  obtain ⟨P,C,E,w₀,hC,hP⟩ := lower_sparse_bank_program unsigned_compare_ram_block herase L hdirect
  obtain ⟨a,hcap⟩ := replay_arena_address_capacity c₀ e₀ hc₀ K H hK.le hH E E
  let F : ℝ := 2*(a:ℝ)+1
  have hF : 1 ≤ F := by dsimp [F]; linarith only [Nat.cast_nonneg (α:=ℝ) a]
  refine ⟨P,C*F^2*(1+D),H,w₀+cwl+a+1,by positivity,hH,?_⟩
  intro k hk σ hvalid w hwidth j hj
  dsimp only
  intro hA hB
  have hunit : 1 ≤ widthReq k σ := Nat.clog_pos (by decide) (by omega)
  have hw₀ : w₀ ≤ w := calc
    w₀ ≤ w₀ * widthReq k σ := Nat.le_mul_of_pos_right _ hunit
    _ ≤ _ := (Nat.mul_le_mul_right _ (show w₀ ≤ w₀+cwl+a+1 by omega)).trans hwidth
  have hwc : cwl * widthReq k σ ≤ w :=
    (Nat.mul_le_mul_right _ (show cwl ≤ w₀+cwl+a+1 by omega)).trans hwidth
  have hwa : (a+1)*widthReq k σ ≤ w :=
    (Nat.mul_le_mul_right _ (show a+1 ≤ w₀+cwl+a+1 by omega)).trans hwidth
  obtain ⟨g,hg,hmatch⟩ := hL k hk σ hvalid w hwc j hj hA hB
  refine ⟨g,hg,?_⟩
  intro ω v hm
  obtain ⟨hforward,hfinished⟩ := hmatch ω v hm
  obtain ⟨houtput,hbound⟩ := hP w hw₀ ω [k] (σ.map Op.words) j
  refine ⟨fun i κ pat out hi ho hout => hforward i κ pat out hi ho (houtput _ hout),?_⟩
  intro hfinish
  obtain ⟨hstop,htrace,m,hret,hjobs⟩ := hfinished hfinish
  refine ⟨hstop,m,hret,?_⟩
  intro U V Q S T hU hV hQ hjobA hjobB hquery
  have hs : 0 ≤ S := jobSpaceNonneg hjobA
  have ht : 0 ≤ T := jobSpaceNonneg hjobB
  have hbank := hjobs U V Q S T hU hV hQ hjobA hjobB hquery
  let n := nAt k σ j
  have haddr : BankTrace L ω [k] (σ.map Op.words) j (fun _ z => E+(E+1)*(z+1) < 2^(w-1)) := by
    intro i hi st hst r hr
    have hsize := sizeRange k hk σ i (hi.trans hj)
    exact (hcap k (nAt k σ i) _ hsize.1 (htrace i hi st hst r hr)).2.2 σ w hsize.2 hwa
  have hheight : BankTrace L ω [k] (σ.map Op.words) j (fun i z => i=j → Nat.clog 2 (z+2) ≤ a*Nat.clog 2 n) := by
    rintro i hi st hst r hr rfl
    let z := (bankRun L ω st r).cells.support.card
    have hb := (hcap k n z (sizeRange k hk σ i hj).1 (htrace i hi st hst r hr)).2.1
    have hz : z+2 ≤ E+(E+1)*(z+1)+1 := by nlinarith
    exact (Nat.clog_mono_right 2 hz).trans hb
  have hhost := hbound _ _ (a*Nat.clog 2 n) haddr hheight hbank
  have hlog := heightCharge a n (sizeRange k hk σ j hj).1
  change (1 ≤ logN k σ j ∧ ((a*Nat.clog 2 n:ℕ):ℝ)+1 ≤ F*logN k σ j) at hlog
  let B := backgroundScript k σ j
  let q := phaseLength (prefixSize k σ B.start)
  let r := j-1-B.start
  let X := 1+(if j=0 then (2:ℝ)^k else 1)*(U+V)+Q+((sweptSlots m q (r+1)-sweptSlots m q r:ℕ):ℝ)
  let Y := 1+(n:ℝ)+S+T+((m-sweptSlots m q r:ℕ):ℝ)
  have hX : 1 ≤ X := by
    have huv : 0 ≤ U+V := add_nonneg (hK.le.trans hU) (hK.le.trans hV)
    have hfac : 0 ≤ if j=0 then (2:ℝ)^k else 1 := by split <;> positivity
    dsimp only [X]
    linarith only [mul_nonneg hfac huv,hQ,Nat.cast_nonneg (α:=ℝ) (sweptSlots m q (r+1)-sweptSlots m q r)]
  have hY : 1 ≤ Y := by
    dsimp only [Y]
    linarith only [Nat.cast_nonneg (α:=ℝ) n,hs,ht,Nat.cast_nonneg (α:=ℝ) (m-sweptSlots m q r)]
  obtain ⟨htime,hspace'⟩ := absorbCharges C D F (logN k σ j) (((a*Nat.clog 2 n:ℕ):ℝ)+1)
    X Y p hC hD hF hlog.1 (by positivity) hlog.2 hX hY
  exact enlarge htime hspace' hhost
