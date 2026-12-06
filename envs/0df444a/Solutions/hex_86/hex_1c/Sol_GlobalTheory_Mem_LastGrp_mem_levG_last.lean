-- Prove2me | solution 1 for GlobalTheory.Mem.LastGrp.mem_levG_last
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:23:03.287005+00:00
-- url     : https://prove2.me/submissions/5900b358-37a0-49d9-b179-7cb5dc67951d

import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_50.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFlagBasisVectorEqSingleOfNoExtra
import Theorems.hex_81.hex_ab.Thm_Formalism_L2_Forms_rSym_rSD
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_CongLevel_extE_inX
import Theorems.hex_1d.hex_11.Thm_GlobalTheory_CongLevel_extendByIdOnLastCoordsLinearEquiv_mem_firstRowGroup
import Theorems.hex_6d.hex_b5.Thm_GlobalTheory_Mem_Col2_redGL_surjective
import Theorems.hex_e9.hex_ee.Thm_GlobalTheory_Mem_LastGrp_mem_JGsym_c
import Theorems.hex_48.hex_6b.Thm_GlobalTheory_TopStep_redGL_val
import Theorems.hex_cd.hex_3c.Thm_GlobalTheory_TopStep_redV_redGL
import Theorems.hex_f6.hex_e3.Thm_GlobalTheory_TypePrimeUnif_intAt_div_qOf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LastGrp
open GlobalTheory.TopStep
theorem solution : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))) (G : ChGlob X R.m) (m2 : ℕ), X.Ok → Pr.Ok → IsSel X sel → L.Ok Ch sel mu cst G m2 → cst.sharp = true → ∀ (j : ℕ), j + 1 = R.m → ∀ (b : L.β j) (w : {w // w ∈ Pr.vGs}) (κ : Type) [Field κ] (e : (𝓞 X.E ⧸ w.1.asIdeal) ≃+* κ) (M : GL (Fin (R.N j)) (𝓞 X.E ⧸ w.1.asIdeal)), Matrix.GeneralLinearGroup.map e.toRingHom M ∈ JSymG κ (R.N j) R.k (rSD R) R.t false → M ∈ (L.levG j b w).H := by
  intro X Pr R Ch sel S mu cst L G m2 hX hPr hsel hL hs j hj b w κ _ e M hM
  have hm := hL.hm
  obtain rfl : j = m2 + 1 := by omega
  have hc : cOf R (m2 + 1) = 0 := by unfold cOf; omega
  rw [hL.grpG]
  obtain ⟨k0, hk0⟩ := GlobalTheory.Mem.Col2.redGL_surjective (n := R.N (m2 + 1)) w.1 M
  refine ⟨k0.1, ?_, fun x hx => by rw [redV_redGL k0 hx, hk0]⟩
  rw [hL.last_h]
  have hd := GlobalTheory.TypePrimeUnif.intAt_div_qOf X Pr hX hPr w.1 w.2
  have eM : ∀ x y, redMat k0 x y = M.1 x y := fun x y => by rw [← redGL_val, hk0]
  have eMi : ∀ x y, redMat k0⁻¹ x y = (M⁻¹).1 x y := fun x y => by rw [← redGL_val, map_inv, hk0]
  obtain ⟨hA, hB⟩ := hM
  have hr : rSym R.k R.rS = R.r := rSym_rSD R
  have hn : rSym R.k R.rS ≤ R.N (m2 + 1) := by
    rw [hr]
    unfold Ranks.r Ranks.N
    have := Nat.le_mul_of_pos_right (m2 + 1) (by omega : 0 < R.t + 1)
    omega
  have ent : ∀ x y, ((Matrix.GeneralLinearGroup.map e.toRingHom M : GL _ _) : Matrix _ _ _) x y = e (M.1 x y) :=
    fun _ _ => rfl
  have ent' : ∀ x y, (((Matrix.GeneralLinearGroup.map e.toRingHom M)⁻¹ : GL _ _) : Matrix _ _ _) x y = e ((M⁻¹).1 x y) :=
    fun x y => by rw [← map_inv]; rfl
  have z : ∀ a, e a = 0 → a = 0 := fun a h => e.injective (h.trans (map_zero e).symm)
  have o : ∀ a, e a = 1 → a = 1 := fun a h => e.injective (h.trans (map_one e).symm)
  have hJ : GlobalTheory.CongLevel.extE (cOf R (m2 + 1)) k0.1 ∈ Jat (Pr := Pr) (R := R) cst.sharp (m2 + 1) w.1 := by
    unfold Jat
    rw [if_pos w.2, hs, if_pos rfl, ← hr]
    refine mem_JGsym_c hd hc hn k0 (fun x y hxy => ?_) (fun x y hxy => ?_) (fun x hx => ?_) (fun x y hx hy => ?_)
    · rw [eM]; exact z _ (by rw [← ent]; exact hA.1 x y hxy)
    · rw [eMi]; exact z _ (by rw [← ent']; exact hB.1 x y hxy)
    · rw [eM]; exact o _ (by rw [← ent]; exact hA.2.1 x hx)
    · rw [eM]; exact z _ (by rw [← ent]; exact hA.2.2.1 x y hx hy)
  exact ⟨GlobalTheory.CongLevel.extE (cOf R (m2 + 1)) k0.1, ⟨GlobalTheory.CongLevel.extendByIdOnLastCoordsLinearEquiv_mem_firstRowGroup _ _, by simpa using hJ⟩,
    GlobalTheory.CongLevel.extE_inX _ _⟩
