-- Prove2me | solution 1 for DynApproxIdx.Main.erase_strided_ram_block
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:22:07.637227+00:00
-- url     : https://prove2.me/submissions/68885d75-deba-4dab-95ba-d67130b1f2e6

import Definitions.hex_9b.hex_ad.Def_DynApproxIdx_Main_RetirementSweep

open DynBrooks DynApproxIdx.Main

private def NoNew {w : ℕ} (a b : Config w) : Prop :=
  ∀ i, i ≠ 0 → i ≠ 1 → a.mem i = 0 → b.mem i = 0

private theorem combine {w : ℕ} {a b c : Config w} (h : NoNew a b) (g : NoNew b c) : NoNew a c :=
  fun i h0 h1 he => g i h0 h1 (h i h0 h1 he)

private theorem footprint {w : ℕ} {c d : Config w} (h : NoNew c d) : usedCells d ≤ usedCells c + 2 := by
  let S := {i : ℕ | c.mem i ≠ 0}
  have sub : {i : ℕ | d.mem i ≠ 0} ⊆ insert 0 (insert 1 S) := by
    intro i hi
    by_cases hz : i = 0
    · exact Or.inl hz
    by_cases ho : i = 1
    · exact Or.inr (Or.inl ho)
    exact Or.inr (Or.inr (fun he => hi (h i hz ho he)))
  calc
    _ ≤ (insert 0 (insert 1 S)).encard := Set.encard_mono sub
    _ ≤ (insert 1 S).encard + 1 := Set.encard_insert_le _ _
    _ ≤ (S.encard+1)+1 := by gcongr; exact Set.encard_insert_le _ _
    _ = _ := by change _ = S.encard + 2; rw [add_assoc]; rfl

private theorem advance {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w) (n r : ℕ) :
    run P η c (n+r) = run P η (run P η c n) r := by
  rw [Nat.add_comm n r,run,Function.iterate_add_apply]
  rfl

private abbrev hit (a base stride m : ℕ) := ∃ i < m, a = base+i*stride

private theorem hit_next (a b s m : ℕ) :
    hit a b s (m+1) ↔ a = b ∨ hit a (b+s) s m := by
  constructor
  · rintro ⟨i,hi,ha⟩
    cases i with
    | zero => exact Or.inl (by simpa using ha)
    | succ i =>
      exact Or.inr ⟨i,by omega,by simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha⟩
  · rintro (ha|⟨i,hi,ha⟩)
    · exact ⟨0,by omega,by simpa using ha⟩
    · exact ⟨i+1,by omega,by simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha⟩

private theorem sweep {P : Program} {entry w : ℕ} (η : ℕ → BitVec w)
    (block : ∀ i < 5, P[entry+i]? = (eraseBlock entry)[i]?) (hw : 0 < w)
    (stride m base : ℕ) (c : Config w) (hm : m < 2^(w-1)) (hpc : c.pc = entry)
    (h0 : c.mem 0 = BitVec.ofNat w base) (h1 : c.mem 1 = BitVec.ofNat w m)
    (h2 : c.mem 2 = 1) (h3 : c.mem 3 = 0) (h4 : c.mem 4 = BitVec.ofNat w stride)
    (safe : ∀ i < m, 5 ≤ base+i*stride ∧ base+i*stride < 2^w) :
    let d := run P η c (5*m+2)
    d.pc = entry+5 ∧ d.mem 0 = BitVec.ofNat w (base+m*stride) ∧
    d.coinPos = c.coinPos ∧ d.input = c.input ∧ d.output = c.output ∧
    (∀ a ≥ 5, d.mem a = (if _ : hit a base stride m then 0 else c.mem a)) ∧
    ∀ z ≤ 5*m+2, NoNew c (run P η c z) := by
  classical
  have I0 : P[entry]? = some (.sub 1 1 2) := by simpa [eraseBlock] using block 0 (by decide)
  have I1 : P[entry+1]? = some (.bltz 1 (entry+5)) := by simpa [eraseBlock] using block 1 (by decide)
  have I2 : P[entry+2]? = some (.store 0 3) := by simpa [eraseBlock] using block 2 (by decide)
  have I3 : P[entry+3]? = some (.add 0 0 4) := by simpa [eraseBlock] using block 3 (by decide)
  have I4 : P[entry+4]? = some (.jmp entry) := by simpa [eraseBlock] using block 4 (by decide)
  induction m generalizing c base with
  | zero =>
    let s₁ := c.assign 1 (-1)
    have h₁ : step P η c = s₁ := by simp [step,hpc,I0,h1,h2,s₁]
    have pc₁ : s₁.pc = entry+1 := by simp [s₁,Config.assign,hpc]
    have ms₁ : (s₁.mem 1).msb = true := by
      simp only [s₁,Config.assign,Function.update_self]
      exact (congrArg BitVec.msb (BitVec.neg_one_eq_allOnes (w:=w))).trans (BitVec.msb_allOnes hw)
    have h₂ : step P η s₁ = {s₁ with pc:=entry+5} := by simp [step,pc₁,I1,ms₁]
    have hr : run P η c 2 = {s₁ with pc:=entry+5} := by change step P η (step P η c) = _; rw [h₁,h₂]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.zero_mul,Nat.add_zero,hr]
    refine ⟨by trivial,?_,by trivial,by trivial,by trivial,?_,?_⟩
    · simpa [s₁,Config.assign] using h0
    · intro a ha
      have hh : ¬hit a base stride 0 := by simp [hit]
      simp [hh,s₁,Config.assign,Function.update_of_ne (by omega : a≠1)]
    · intro z hz i hi0 hi1 hi
      have hs : s₁.mem i = 0 := by simpa [s₁,Config.assign,Function.update_of_ne hi1] using hi
      interval_cases z
      · exact hi
      · change (step P η c).mem i = 0; rw [h₁]; exact hs
      · rw [hr]; exact hs
  | succ m ih =>
    have hh : 1 < 2^w := (Nat.one_lt_pow_iff (by omega : w ≠ 0)).mpr (by decide)
    have hdec : BitVec.ofNat w (m+1) - 1 = BitVec.ofNat w m := by
      simpa using (BitVec.ofNat_sub_ofNat_of_le (w:=w) (m+1) 1 hh (by omega))
    have hsign : (BitVec.ofNat w m).msb = false := by
      rw [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      · simp; omega
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w-1 ≤ w by omega)
        omega
    obtain ⟨hb,hbw⟩ := safe 0 (by omega)
    simp only [Nat.zero_mul,Nat.add_zero] at hb hbw
    let s₁ := c.assign 1 (BitVec.ofNat w m)
    let s₂ := {s₁ with pc:=entry+2}
    let s₃ := s₂.assign base 0
    let s₄ := s₃.assign 0 (BitVec.ofNat w (base+stride))
    let s₅ := {s₄ with pc:=entry}
    have h₁ : step P η c = s₁ := by simp only [step,hpc,I0,h1,h2,hdec,s₁]
    have pc₁ : s₁.pc = entry+1 := by simp [s₁,Config.assign,hpc]
    have h₂ : step P η s₁ = s₂ := by
      have he : s₁.mem 1 = BitVec.ofNat w m := by simp [s₁,Config.assign]
      simp [step,pc₁,I1,he,hsign,s₂]
    have h₃ : step P η s₂ = s₃ := by
      have hptr : (s₂.mem 0).toNat = base := by simp [s₂,s₁,Config.assign,h0,Nat.mod_eq_of_lt hbw]
      have hzero : s₂.mem 3 = 0 := by simp [s₂,s₁,Config.assign,h3]
      simp [step,show s₂.pc = entry+2 from rfl,I2,hptr,hzero,s₃]
    have h₄ : step P η s₃ = s₄ := by
      have hp : s₃.pc=entry+3 := by simp [s₃,s₂,Config.assign,Nat.add_assoc]
      have hp0 : s₃.mem 0 = BitVec.ofNat w base := by
        simp [s₃,s₂,s₁,Config.assign,Function.update_of_ne (by omega : 0≠base),h0]
      have hp4 : s₃.mem 4 = BitVec.ofNat w stride := by
        simp [s₃,s₂,s₁,Config.assign,Function.update_of_ne (by omega : 4≠base),h4]
      simp [step,hp,I3,hp0,hp4,s₄,BitVec.ofNat_add_ofNat]
    have h₅ : step P η s₄ = s₅ := by
      have hp : s₄.pc = entry+4 := by simp [s₄,s₃,s₂,Config.assign,Nat.add_assoc]
      simp [step,hp,I4,s₅]
    have hr : run P η c 5 = s₅ := by
      change step P η (step P η (step P η (step P η (step P η c)))) = _
      rw [h₁,h₂,h₃,h₄,h₅]
    have safe' (i : ℕ) (hi : i < m) := safe (i+1) (by omega)
    have hm' := ih (base+stride) s₅ (by omega) rfl
      (by simp [s₅,s₄,Config.assign])
      (by simp [s₅,s₄,s₃,s₂,s₁,Config.assign,Function.update_of_ne (by omega : 1≠base)])
      (by simp [s₅,s₄,s₃,s₂,s₁,Config.assign,Function.update_of_ne (by omega : 2≠base),h2])
      (by simp [s₅,s₄,s₃,s₂,s₁,Config.assign,Function.update_of_ne (by omega : 3≠base),h3])
      (by simp [s₅,s₄,s₃,s₂,s₁,Config.assign,Function.update_of_ne (by omega : 4≠base),h4])
      (fun i hi => by simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using safe' i hi)
    obtain ⟨hpc',hptr,hcoin,hinput,hout,hdata,hprefix⟩ := hm'
    have htime : 5*(m+1)+2 = 5+(5*m+2) := by omega
    rw [htime,advance,hr]
    refine ⟨hpc',?_,hcoin,hinput,hout,?_,?_⟩
    · simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hptr
    · intro a ha
      have hbefore : s₅.mem a = (if a=base then 0 else c.mem a) := by
        change Function.update (Function.update (Function.update c.mem 1 _) base 0) 0 _ a = _
        rw [Function.update_of_ne (by omega : a ≠ 0)]
        by_cases he : a=base
        · rw [he,Function.update_self,if_pos rfl]
        · rw [Function.update_of_ne he,Function.update_of_ne (by omega : a ≠ 1),if_neg he]
      rw [hdata a ha,hbefore]
      by_cases he : a=base <;> by_cases ht : hit a (base+stride) stride m <;> simp [hit_next,he,ht]
    · have hpartial (z : ℕ) (hz : z ≤ 5) : NoNew c (run P η c z) := by
        intro a ha0 ha1 ha
        have first : s₁.mem a = 0 := by simpa [s₁,Config.assign,Function.update_of_ne ha1] using ha
        have third : s₃.mem a = 0 := by
          by_cases he : a=base <;> simp [s₃,s₂,Config.assign,Function.update,he,first]
        have fourth : s₄.mem a = 0 := by simpa [s₄,Config.assign,Function.update_of_ne ha0] using third
        interval_cases z
        · exact ha
        · change (step P η c).mem a = 0; rw [h₁]; exact first
        · change (step P η (step P η c)).mem a = 0; rw [h₁,h₂]; exact first
        · change (step P η (step P η (step P η c))).mem a = 0; rw [h₁,h₂,h₃]; exact third
        · change (step P η (step P η (step P η (step P η c)))).mem a = 0; rw [h₁,h₂,h₃,h₄]; exact fourth
        · rw [hr]; exact fourth
      intro z hz
      by_cases small : z≤5
      · exact hpartial z small
      · obtain ⟨r,rr⟩ : ∃ r, z = 5+r := ⟨z-5,by omega⟩
        subst z
        rw [advance,hr]
        have hpre := hpartial 5 le_rfl
        rw [hr] at hpre
        exact combine hpre (hprefix r (by omega))

theorem solution : EraseBlockSpec := by
  intro P entry block w η c base stride m hw hm hpc h0 h1 h2 h3 h4 safe
  obtain ⟨hp,hb,hc,hi,ho,hd,hs⟩ := sweep η block hw stride m base c hm hpc h0 h1 h2 h3 h4 safe
  exact ⟨hp,hb,hc,hi,ho,hd,fun z hz => footprint (hs z hz)⟩
