-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.stageC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:53:52.226313+00:00
-- url     : https://prove2.me/submissions/0d598509-5410-4d58-af2f-058a68b3e98c

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_ae.hex_66.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsExist
import Definitions.hex_e2.hex_9c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DeltaRing
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_9e.hex_d8.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_Density
import Definitions.hex_5d.hex_1d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_CornerSimple
import Definitions.hex_eb.hex_8c.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_MemCcIdealIffForall
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
import Theorems.hex_65.hex_2d.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcSpan
import Theorems.hex_23.hex_f7.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_mem_bcT
import Theorems.hex_67.hex_bb.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcLocal
import Theorems.hex_76.hex_96.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_absIrrExt
import Theorems.hex_46.hex_35.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcRank
import Theorems.hex_36.hex_a4.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcSplit
import Theorems.hex_ef.hex_6a.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcM_mem
import Theorems.hex_1c.hex_34.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_bcM_mul
import Theorems.hex_71.hex_c1.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_sep_ext
import Theorems.hex_e2.hex_2b.Thm_Formalism_NG_vccBaseChange
import Theorems.hex_7e.hex_85.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_blk_mul
import Theorems.hex_48.hex_20.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_blockPoly_map
import Theorems.hex_cd.hex_64.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_charpolyRev_map
import Theorems.hex_a4.hex_d5.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyApp_charpolyRev_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR
set_option maxHeartbeats 1000000
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution : StatStageC := by
  intro O O' _ _ _ _ _ _ _ _ _ e he X _ T d _ _ G _ r π t bl χ₁ ε hP hA eB e₁ hI g₀ s hsm hes hse hsπ
    hsep hspl
  obtain ⟨hloc, hpts, hG1, hbd, hc1, hχ⟩ := hP
  obtain ⟨heBm, he1m, heBB, he11, heB1, he1B, hrkB, hrk1, heBπ, he1π⟩ := hI
  let j : O →+* O' := algebraMap O O'
  have hj : Function.Injective j := FaithfulSMul.algebraMap_injective O O'
  have hjl : IsLocalHom (algebraMap O O') := inferInstance
  let ι : O →+* FractionRing O := algebraMap O (FractionRing O)
  let ι' : O' →+* FractionRing O' := algebraMap O' (FractionRing O')
  have hι' : Function.Injective ι' := IsFractionRing.injective O' (FractionRing O')
  have : Nonempty X := ⟨π⟩
  refine ⟨⟨bcLocal O O' X T hloc, ?_, ?_, ?_, hc1, ?_⟩, ?_, ⟨bcM_mem O' T r heBm, bcM_mem O' T r he1m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨bcM_mem O' T r hsm, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y hxy
    obtain ⟨f, hf, hne⟩ := hpts x y hxy
    exact ⟨_, mem_bcT O' T hf, fun h => hne (hj h)⟩
  · intro g k
    have h1 : (fun x => (Matrix.charpolyRev (bcR O' r g x)).coeff k) =
        fun x => algebraMap O O' ((Matrix.charpolyRev (r g x)).coeff k) := by
      funext x
      show (Matrix.charpolyRev ((r g x).map j)).coeff k = _
      rw [← charpolyRev_map, Polynomial.coeff_map]
    rw [h1]
    exact mem_bcT O' T (hG1 g k)
  · intro g a b hab
    show j (r g π a b) = 0
    rw [hbd g a b hab, map_zero]
  · intro g a ha
    show j (r g π a a) = _
    rw [hχ g a ha, map_mul]
    simp [bcChar, j]
  ·
    let ρ0 : G →* Matrix {a // bl a = 0} {a // bl a = 0} (IsLocalRing.ResidueField O) :=
      { toFun := fun g => ((r g π).toSquareBlock bl 0).map (IsLocalRing.residue O)
        map_one' := by
          rw [map_one]
          ext a b
          by_cases h : a = b
          · subst h; simp [Matrix.toSquareBlock_def]
          · have h' : a.1 ≠ b.1 := fun e => h (Subtype.ext e)
            simp [Matrix.toSquareBlock_def, Matrix.one_apply, h, h']
        map_mul' := fun g h => by
          rw [map_mul, Pi.mul_apply, blk_mul bl (hbd g) 0, Matrix.map_mul] }
    exact absIrrExt _ _ (IsLocalRing.ResidueField.map (algebraMap O O')) _ G ρ0 hA
  · rw [← bcM_mul, heBB]
  · rw [← bcM_mul, he11]
  · rw [← bcM_mul, heB1]; funext x; simp [bcM]
  · rw [← bcM_mul, he1B]; funext x; simp [bcM]
  · intro x
    show (((eB x).map j).map ι').rank = t
    rw [Matrix.map_map, ← hrkB x]
    exact bcRank O _ _ ι (ι'.comp j) d (eB x) (congrFun heBB x)
  · intro x
    show (((e₁ x).map j).map ι').rank = 1
    rw [Matrix.map_map, ← hrk1 x]
    exact bcRank O _ _ ι (ι'.comp j) d (e₁ x) (congrFun he11 x)
  · show (eB π).map j = _
    rw [heBπ]
    ext a b
    by_cases hab : a = b
    · subst hab; by_cases h0 : bl a = 0 <;> simp [h0]
    · simp [Matrix.diagonal_apply_ne _ hab]
  · intro a b hab
    show j (e₁ π a b) = 0
    rw [he1π a b hab, map_zero]
  · rw [← bcM_mul, hes]
  · rw [← bcM_mul, hse]
  · show (s π).map j = 0
    rw [hsπ]; ext a b; simp
  · intro x
    let X0 : Matrix d d O := eB x * r g₀ x * eB x + s x
    have hX0 : (bcM O' eB x * bcR O' r g₀ x * bcM O' eB x + bcM O' s x) = X0.map j := by
      show (eB x).map j * (r g₀ x).map j * (eB x).map j + (s x).map j = _
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add j j.map_add]
    have hpoly : blockPoly ((bcM O' eB x).map ι') ((X0.map j).map ι') =
        (blockPoly (eB x) X0).map (ι'.comp j) := by
      show blockPoly (((eB x).map j).map ι') _ = _
      rw [Matrix.map_map, Matrix.map_map]
      exact (blockPoly_map (ι'.comp j) _ _).symm
    have hinj : Function.Injective (ι'.comp j) := hι'.comp hj
    have hsep' : ((blockPoly (eB x) X0).map (ι'.comp j)).Separable := by
      refine sep_ext _ hinj _ ?_
      rw [blockPoly_map]
      exact hsep x
    have hmm : ∀ u v w : Matrix d d O, u * v = w →
        (u.map j).map ι' * (v.map j).map ι' = (w.map j).map ι' := by
      intro u v w h
      rw [← Matrix.map_mul, ← Matrix.map_mul, h]
    have hbb : eB x * eB x = eB x := congrFun heBB x
    have hbs : eB x * s x = s x := congrFun hes x
    have hsb : s x * eB x = s x := congrFun hse x
    have heX0 : eB x * X0 = X0 := by
      show eB x * (eB x * r g₀ x * eB x + s x) = _
      rw [mul_add, ← mul_assoc, ← mul_assoc, hbb, hbs]
    have hX0e : X0 * eB x = X0 := by
      show (eB x * r g₀ x * eB x + s x) * eB x = _
      rw [add_mul, mul_assoc, hbb, hsb]
    have hrk : ((bcM O' eB x).map ι').rank = t := by
      show (((eB x).map j).map ι').rank = t
      rw [Matrix.map_map, ← hrkB x]
      exact bcRank O _ _ ι (ι'.comp j) d (eB x) (congrFun heBB x)
    obtain ⟨-, -, h3⟩ := bcSplit (FractionRing O') d ((bcM O' eB x).map ι') ((X0.map j).map ι') t
      (hmm _ _ _ (congrFun heBB x)) (hmm _ _ _ heX0) (hmm _ _ _ hX0e) hrk
    rw [hX0]
    exact h3 (hpoly ▸ hsep') (hpoly ▸ hspl x)
  · intro Z
    exact vccBaseChange O O' e he X T (bcT O' T) (bcSpan O O' X T) Z π
end Formalism.RepresentationBoundsCohomology.ringDataObjects
