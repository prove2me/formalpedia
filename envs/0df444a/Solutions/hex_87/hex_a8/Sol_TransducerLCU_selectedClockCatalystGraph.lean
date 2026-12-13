-- Prove2me | solution 1 for TransducerLCU.selectedClockCatalystGraph
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T14:10:08.853103+00:00
-- url     : https://prove2.me/submissions/28a17a5f-e72a-46b8-98f9-a12f2e7751b1

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU

set_option maxHeartbeats 650000 in
private theorem singleClockGraph {H : Type} [Fintype H] [DecidableEq H] (L : ℕ)
    (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ)
    (hG : ∀ k, G k ∈ Matrix.unitaryGroup H ℂ)
    (hO : ∀ k, O k ∈ Matrix.unitaryGroup H ℂ) :
    ∃ Γ : Matrix (Fin L × H) H ℂ,
      clockTransducer G O * Matrix.fromRows (1 : Matrix H H ℂ) Γ =
        Matrix.fromRows (circuitProd G O) Γ ∧
      Γᴴ * Γ = (L : ℂ) • (1 : Matrix H H ℂ) := by
  classical
  let steps := List.ofFn (fun k : Fin L => G k.succ * O k)
  let history := fun n => (steps.take n).foldl (fun V M => M * V) (G 0)
  let Γ : Matrix (Fin L × H) H ℂ := fun a b => history a.1.val a.2 b
  have hstep (k : Fin L) : history (k.val + 1) = (G k.succ * O k) * history k.val := by
    have hk : k.val < steps.length := by simpa [steps] using k.isLt
    unfold history
    rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
    simp [steps]
  have hzero : history 0 = G 0 := rfl
  have hfull : history L = circuitProd G O := by
    have hc : steps.take L = steps := List.take_of_length_le (by simp [steps])
    unfold history
    rw [hc]
    rfl
  have hprefixUnit (n : ℕ) (hn : n ≤ L) : history n ∈ Matrix.unitaryGroup H ℂ := by
    induction n with
    | zero => exact hG 0
    | succ n ih =>
      let k : Fin L := ⟨n, by omega⟩
      change history (k.val + 1) ∈ Matrix.unitaryGroup H ℂ
      rw [hstep k]
      exact (Matrix.unitaryGroup H ℂ).mul_mem
        ((Matrix.unitaryGroup H ℂ).mul_mem (hG _) (hO _)) (ih (by omega))
  have hPriv : clockB G + clockT G O * Γ = Γ := by
    ext a b
    obtain ⟨k, a⟩ := a
    have hf :
        (clockT G O * Γ) (k,a) b =
          ∑ l : Fin L, if k.val = l.val + 1 then
            ((G l.succ * O l) * history l.val) a b else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : k.val = l.val + 1
      · simp [clockT, hl, Γ, Matrix.mul_apply]
      · simp [clockT, hl]
    rw [Matrix.add_apply, hf]
    by_cases hz : k.val = 0
    · have hnot (l : Fin L) : k.val ≠ l.val + 1 := by omega
      simp [clockB, hz, hnot, Γ, hzero]
    · have hn : k.val - 1 < L := by have := k.isLt; omega
      let l : Fin L := ⟨k.val - 1, hn⟩
      have hl : k.val = l.val + 1 := by dsimp [l]; omega
      have hiff (l' : Fin L) : k.val = l'.val + 1 ↔ l' = l := by
        rw [Fin.ext_iff]
        omega
      simp only [clockB, hz, if_false, zero_add, hiff, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Γ]
      rw [hl, hstep]
  have hPub : clockD G + clockE G O * Γ = circuitProd G O := by
    ext a b
    have hf :
        (clockE G O * Γ) a b =
          ∑ l : Fin L, if l.val + 1 = L then
            ((G (Fin.last L) * O l) * history l.val) a b else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l.val + 1 = L
      · simp [clockE, hl, Γ, Matrix.mul_apply]
      · simp [clockE, hl]
    rw [Matrix.add_apply, hf]
    by_cases hz : L = 0
    · have hnot (l : Fin L) : l.val + 1 ≠ L := by omega
      have hG0 : circuitProd G O = G 0 := by rw [← hfull]; change history L = history 0; exact congrArg history hz
      simp [clockD, hz, hnot, hG0]
    · let l : Fin L := ⟨L - 1, by omega⟩
      have hl : l.val + 1 = L := by dsimp [l]; omega
      have hiff (l' : Fin L) : l'.val + 1 = L ↔ l' = l := by
        rw [Fin.ext_iff]
        omega
      have hlast : Fin.last L = l.succ := Fin.ext hl.symm
      simp only [clockD, hz, if_false, zero_add, hiff, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hlast]
      rw [← hstep, hl, hfull]
      simp
  refine ⟨Γ, ?_, ?_⟩
  · rw [clockTransducer, Matrix.fromBlocks_mul_fromRows, mul_one, Matrix.mul_one, hPub, hPriv]
  · ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hId (k : Fin L) : (history k.val)ᴴ * history k.val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (hprefixUnit _ k.isLt.le)
    calc
      _ = ∑ k : Fin L, ((history k.val)ᴴ * history k.val) a b := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rfl
      _ = _ := by simp [hId, nsmul_eq_mul, Matrix.smul_apply]

private def publicSigma (Ix H : Type) : Ix × H ≃ Σ _ : Ix, H where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.1, x.2)
  left_inv := by rintro ⟨_,_⟩; rfl
  right_inv := by rintro ⟨_,_⟩; rfl

private def privateSigma {Ix : Type} (C : Ix → ℕ) (H : Type) :
    ((Σ j : Ix, Fin (C j)) × H) ≃ Σ j : Ix, Fin (C j) × H where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := (⟨x.1, x.2.1⟩, x.2.2)
  left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
  right_inv := by rintro ⟨_,⟨_,_⟩⟩; rfl

private def clockSigma {Ix : Type} (C : Ix → ℕ) (H : Type) :
    (Ix × H) ⊕ ((Σ j : Ix, Fin (C j)) × H) ≃ Σ j : Ix, H ⊕ (Fin (C j) × H) where
  toFun
    | .inl (j,x) => ⟨j,.inl x⟩
    | .inr (⟨j,k⟩,x) => ⟨j,.inr (k,x)⟩
  invFun
    | ⟨j,.inl x⟩ => .inl (j,x)
    | ⟨j,.inr (k,x)⟩ => .inr (⟨j,k⟩,x)
  left_inv := by rintro (⟨_,_⟩ | ⟨⟨_,_⟩,_⟩) <;> rfl
  right_inv := by rintro ⟨_,_ | ⟨_,_⟩⟩ <;> rfl

private theorem combineRows {H Ix : Type} [DecidableEq Ix] (C : Ix → ℕ)
    (F : Ix → Matrix H H ℂ) (G : ∀ j, Matrix (Fin (C j) × H) H ℂ) :
    (Matrix.blockDiagonal' (fun j => Matrix.fromRows (F j) (G j))).submatrix
        (clockSigma C H) (publicSigma Ix H) =
      Matrix.fromRows
        ((Matrix.blockDiagonal' F).submatrix (publicSigma Ix H) (publicSigma Ix H))
        ((Matrix.blockDiagonal' G).submatrix (privateSigma C H) (publicSigma Ix H)) := by
  ext a b
  rcases a with ⟨j,x⟩ | ⟨⟨j,k⟩,x⟩ <;> rcases b with ⟨l,y⟩ <;>
    by_cases h : j = l
  all_goals
    first
    | subst l
      rfl
    | simp [clockSigma, publicSigma, privateSigma, Matrix.blockDiagonal'_apply, h]

private theorem regroupSelect {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys]
    [Fintype Sig] [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r) (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) :
    selectTransducer D P =
      (Matrix.blockDiagonal' (fun j => clockTransducer (D.G j) (D.Q P j))).submatrix
        (clockSigma D.C _) (clockSigma D.C _) := by
  ext a b
  rcases a with ⟨j,x⟩ | ⟨⟨j,k⟩,x⟩ <;>
    rcases b with ⟨l,y⟩ | ⟨⟨l,t⟩,y⟩ <;> by_cases h : j = l
  all_goals
    first
    | subst l
      simp [selectTransducer, Matrix.fromBlocks, clockSigma, Matrix.blockDiagonal'_apply,
        clockTransducer]
    | simp [selectTransducer, Matrix.fromBlocks, clockSigma, Matrix.blockDiagonal'_apply, h]

set_option maxHeartbeats 850000 in
theorem solution {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys]
    [Fintype Sig] [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r) (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ)
    (hP : ∀ k, P k ∈ Matrix.unitaryGroup _ ℂ) :
    let M : Matrix (Ix × (Sig × Sys)) (Ix × (Sig × Sys)) ℂ :=
      fun x y => if x.1 = y.1 then D.U P x.1 x.2 y.2 else 0
    ∃ Γ : Matrix (D.SelIdx × (Sig × Sys)) (Ix × (Sig × Sys)) ℂ,
      selectTransducer D P * Matrix.fromRows (1 : Matrix (Ix × (Sig × Sys)) (Ix × (Sig × Sys)) ℂ) Γ =
        Matrix.fromRows M Γ ∧
      Γᴴ * Γ = Matrix.diagonal (fun x : Ix × (Sig × Sys) => (D.C x.1 : ℂ)) := by
  classical
  have hQ (j : Ix) (k : Fin (D.C j)) : D.Q P j k ∈ Matrix.unitaryGroup _ ℂ := by
    unfold SharedCircuits.Q
    split_ifs
    · apply Matrix.mem_unitaryGroup_iff.mpr
      change (P (D.label j k).1)ᴴ * ((P (D.label j k).1)ᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (hP _)
    · exact hP _
  have hEach (j : Ix) := singleClockGraph (D.C j) (D.G j) (D.Q P j) (D.G_unitary j) (hQ j)
  choose Γj hΓ hGram using hEach
  let eA := publicSigma Ix (Sig × Sys)
  let eB := privateSigma D.C (Sig × Sys)
  let Γ := (Matrix.blockDiagonal' Γj).submatrix eB eA
  refine ⟨Γ, ?_, ?_⟩
  · have hI : ((Matrix.blockDiagonal' (fun _ : Ix => (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ))).submatrix
        eA eA) = 1 := by
      change (Matrix.blockDiagonal' (1 : ∀ _ : Ix, Matrix (Sig × Sys) (Sig × Sys) ℂ)).submatrix eA eA = 1
      rw [Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]
    have hM : ((Matrix.blockDiagonal' (fun j => D.U P j)).submatrix eA eA) =
        (fun x y : Ix × (Sig × Sys) => if x.1 = y.1 then D.U P x.1 x.2 y.2 else 0) := by
      ext ⟨j,x⟩ ⟨l,y⟩
      by_cases h : j = l
      · subst l
        simp [eA, publicSigma]
      · simp [eA, publicSigma, Matrix.blockDiagonal'_apply, h]
    have hIn := combineRows D.C (fun _ => (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)) Γj
    have hOut := combineRows D.C (fun j => D.U P j) Γj
    change selectTransducer D P * Matrix.fromRows 1 Γ =
      Matrix.fromRows (fun x y => if x.1 = y.1 then D.U P x.1 x.2 y.2 else 0) Γ
    rw [← hI, ← hM]
    unfold Γ
    rw [← hIn, ← hOut, regroupSelect D P]
    let T := Matrix.blockDiagonal' (fun j => clockTransducer (D.G j) (D.Q P j))
    let J := Matrix.blockDiagonal' (fun j => Matrix.fromRows (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ) (Γj j))
    let K := Matrix.blockDiagonal' (fun j => Matrix.fromRows (D.U P j) (Γj j))
    let e := clockSigma D.C (Sig × Sys)
    change T.submatrix e e * J.submatrix e eA = K.submatrix e eA
    have hc : T * J = K := by
      unfold T J K
      rw [← Matrix.blockDiagonal'_mul]
      exact congrArg Matrix.blockDiagonal' (funext hΓ)
    exact (Matrix.submatrix_mul_equiv T J e e eA).trans
      (congrArg (fun M => M.submatrix e eA) hc)
  · unfold Γ
    rw [Matrix.conjTranspose_submatrix, Matrix.blockDiagonal'_conjTranspose,
      Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal'_mul]
    simp_rw [hGram]
    ext ⟨j,x⟩ ⟨l,y⟩
    by_cases h : j = l
    · subst l
      simp [eA, publicSigma, Matrix.one_apply, Matrix.diagonal_apply, mul_ite]
    · simp [eA, publicSigma, Matrix.blockDiagonal'_apply, Matrix.diagonal_apply, h]
