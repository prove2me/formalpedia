-- Prove2me | solution 1 for GlobalTheory.ExportFromInputs.export_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:40:28.154407+00:00
-- url     : https://prove2.me/submissions/748c2249-041e-4a7e-85f8-28847744cbf5

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
import Theorems.hex_89.hex_77.Thm_GlobalTheory_ExportFromInputs_isLatIn_smul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ExportFromInputs_isLatIn_of_span
import Theorems.hex_dc.hex_a0.Thm_GlobalTheory_ExportFromInputs_map_baseChange
import Theorems.hex_49.hex_6c.Thm_GlobalTheory_ExportFromInputs_torsionFree_tensor
import Theorems.hex_59.hex_99.Thm_GlobalTheory_ExportFromInputs_index_extend
import Theorems.hex_5b.hex_04.Thm_GlobalTheory_ExportFromInputs_index_unscale
import Theorems.hex_49.hex_01.Thm_GlobalTheory_ExportFromInputs_isLatIn_of_index_le
import Theorems.hex_8d.hex_f6.Thm_GlobalTheory_ExportFromInputs_card_ne_zero
import Theorems.hex_2c.hex_06.Thm_GlobalTheory_ExportFromInputs_isLatIn_B
import Theorems.hex_31.hex_fd.Thm_GlobalTheory_ExportFromInputs_map_AO
import Theorems.hex_3c.hex_2d.Thm_GlobalTheory_ExportFromInputs_natCast_l_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3a.hex_48.Thm_GlobalTheory_TwistInputsTest_mem_typeSubspace_iff_unipotent_character
import Theorems.hex_03.hex_27.Thm_GlobalTheory_isLatIn_baseChange
import Theorems.hex_aa.hex_f8.Thm_GlobalTheory_sIdx_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportFromInputs
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open GlobalTheory.TwistInputsTest
namespace GlobalTheory.ExportFromInputs
theorem _root_.solution (E : ExpDat Y) (i : X.Tw) (hi : X.NonzeroIndexPlace i) (j : ℕ) (hj : j ∈ Finset.Icc 1 D.R.m) (b : Bool)
    (S : Finset (Y.Dat i j b)) (h3 : IsotypicPartsInternalDirectSum Y E) (h7 : admT4 Y E)
    (hF : FullRk Y E i j b (SgJ Y E i j b)) (hS : BasisOf Y i j b (SgJ Y E i j b) S)
    (k : ℕ) (Q : Finset (PlE D.host)) (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ) (hψ : TwOK i k Q ψ) (hu : UnrG ψ)
    (e : ℝ)
    (H : ∀ T : Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b),
      IsLatIn T (((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k)) →
      (ThPsi Y i j b k Q ψ (SgJ Y E i j b)).map ((AO Y i j b).baseChange (X.Ok i k)) ≤ T →
      sIdx (X.l i) ((Mall Y i j b ⊓ (V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k)) T ≤
        sIdx (X.l i) (Mall Y i j b ⊓ (V0 Y i j b).restrictScalars (X.O i))
          ((Th Y i j b (SgJ Y E i j b)).map (AO Y i j b)) + e) :
    IdxAt Y i j b (SgJ Y E i j b) k Q ψ e ∧
      IsLatIn (eThPsi Y i j b k Q ψ (SgJ Y E i j b)) (((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k)) ∧
      InclAt Y i j b (SgJ Y E i j b) k Q ψ := by
  obtain ⟨-, hfg, hsp, -, -, hty⟩ := h3 i hi j hj b
  haveI : FaithfulSMul (X.O i) (X.Ok i k) := (faithfulSMul_iff_algebraMap_injective _ _).2 (X.Ok_inj i k)
  haveI := X.Ok_fin i k
  haveI : IsLocalHom (algebraMap (X.O i) (X.Ok i k)) := Algebra.IsIntegral.isLocalHom _ _
  have hB := isLatIn_B Y i j b hfg hsp
  have hBk := isLatIn_baseChange (X.Ok i k) (X.Ok_inj i k) hB
  have hincl : InclAt Y i j b (SgJ Y E i j b) k Q ψ :=
    Submodule.map_mono (h7 i hi j hj b k Q ψ hψ _ subset_rfl)
  have htf : ∀ (c : X.Ok i k) (w : X.Ok i k ⊗[X.O i] Y.Fm i j b), c ≠ 0 → c • w = 0 → w = 0 :=
    torsionFree_tensor
  have hc := card_ne_zero (X := X) i
  have hck : algebraMap (X.O i) (X.Ok i k) (D.what₂.restRowsFiniteGroupCard : ℕ) ≠ 0 := (map_ne_zero_iff _ (X.Ok_inj i k)).2 hc
  have hmap : ∀ T : Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b),
      T.map ((AO Y i j b).baseChange (X.Ok i k)) = (T.map ((eO Y i j b).baseChange (X.Ok i k))).map
        (algebraMap (X.O i) (X.Ok i k) (D.what₂.restRowsFiniteGroupCard : ℕ) • LinearMap.id) := by
    intro T
    rw [← Submodule.map_comp, AO, LinearMap.baseChange_smul, algebraMap_smul]
    rfl

  have hXfg : (eThPsi Y i j b k Q ψ (SgJ Y E i j b)).FG :=
    (((Y.MtLat_fg i j b k Q ψ).map _).map _).of_le hincl
  have hXle : eThPsi Y i j b k Q ψ (SgJ Y E i j b) ≤
      ((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k) := by
    have h1 : ThPsi Y i j b k Q ψ (SgJ Y E i j b) ≤
        ((Fm0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k) :=
      Submodule.span_le.2 (Set.iUnion₂_subset fun a ha => hty k Q ψ hψ hu a ha)
    refine (Submodule.map_mono h1).trans ?_
    rw [map_baseChange]
    rfl
  have hle : (ThPsi Y i j b k Q ψ (SgJ Y E i j b)).map ((AO Y i j b).baseChange (X.Ok i k)) ≤
      eThPsi Y i j b k Q ψ (SgJ Y E i j b) := by
    rw [hmap]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ _ hx
  have hX : IsLatIn (eThPsi Y i j b k Q ψ (SgJ Y E i j b))
      (((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k)) :=
    isLatIn_of_index_le (X.l i) (natCast_l_ne_zero i k).1 (natCast_l_ne_zero i k).2 hBk hXfg hXle
      fun T hT h => H T hT (hle.trans h)

  have hA : IsLatIn ((Th Y i j b (SgJ Y E i j b)).map (AO Y i j b)) ((V0 Y i j b).restrictScalars (X.O i)) := by
    refine isLatIn_of_span ?_ hF.2.2
    rw [← hS.2.2]
    exact Submodule.fg_span (S.finite_toSet.image _)
  have hY : IsLatIn (eTh Y i j b (SgJ Y E i j b)) ((V0 Y i j b).restrictScalars (X.O i)) := by
    have h1 := hA
    rw [map_AO] at h1
    have hinj : Function.Injective (((D.what₂.restRowsFiniteGroupCard : ℕ) : X.O i) •
        (LinearMap.id : Y.Fm i j b →ₗ[X.O i] Y.Fm i j b)) := by
      haveI : Module.IsTorsionFree (X.O i) (Y.Fm i j b) :=
        Module.IsTorsionFree.trans_faithfulSMul (X.O i) (FractionRing (X.O i)) (Y.Fm i j b)
      exact smul_right_injective _ hc
    refine ⟨Submodule.fg_of_fg_map_injective _ hinj h1.1, ?_, fun x hx => ?_⟩
    · refine Submodule.map_mono (f := eO Y i j b) (p' := (Fm0 Y i j b).restrictScalars (X.O i)) ?_
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      exact (mem_typeSubspace_iff_unipotent_character Y i j b _).2 (E.theta_base_equivariant i j b a ha)
    · obtain ⟨c, hc0, y, hy, h⟩ := h1.2.2 x hx
      exact ⟨c, hc0, h ▸ Submodule.smul_mem _ _ hy⟩
  have hYk := isLatIn_baseChange (X.Ok i k) (X.Ok_inj i k) hY
  have hbound := H _ (by rw [hmap]; exact isLatIn_smul hX hck) le_rfl
  rw [← (sIdx_baseChange (X.O i) (X.Ok i k) (X.Ok_inj i k) _ (X.l i) _ _ _ hB hA).2, ← map_baseChange (AO Y i j b),
    hmap, hmap, map_baseChange] at hbound
  have hfin := index_unscale htf (X.l i) hBk hYk hX hck hbound
  refine ⟨?_, hX, hincl⟩
  intro O' _ _ _ _ _ _ hinj hfin' M hM
  exact index_extend hinj (X.l i) hYk hX hfin M hM
end GlobalTheory.ExportFromInputs
