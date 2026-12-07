-- Prove2me | solution 1 for UpperTheory.GalS.mem_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:22:57.318505+00:00
-- url     : https://prove2.me/submissions/970980bf-041d-45a1-9bec-4a038546d6c3

import Definitions.hex_19.hex_26.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConjAlt
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_e0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfIsPlaceOver
import Definitions.hex_95.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_PowEqOneOfRoots
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_VecInv_Stab_one
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_19.hex_86.Thm_ReciprocityTheory_Gal_isClosed_Ine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne
open scoped commutatorElement
open UpperTheory UpperTheory.GalS
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace UpperTheory.GalS
theorem _root_.solution {n : ℕ} {a : WDRep h (Fin n → ℂ)} (ha : a.Tame) {γ : G E Ω} (hγ : TameGenAt A γ)
    (S : Subgroup (End ℂ (Fin n → ℂ))ˣ) (h1 : a.ρ.toHomUnits (ineIncl h ⟨γ, hγ.1⟩) ∈ S) (σ : Ine (F := E) A) :
    a.ρ.toHomUnits (ineIncl h σ) ∈ S := by
  let K : Subgroup (Ine (F := E) A) := S.comap (a.ρ.toHomUnits.comp (ineIncl h))
  have one : ∀ τ : Ine (F := E) A, a.ρ (ineIncl h τ) = 1 → τ ∈ K := fun τ e => by
    have : a.ρ.toHomUnits (ineIncl h τ) = 1 := Units.ext e
    show a.ρ.toHomUnits (ineIncl h τ) ∈ S
    rw [this]; exact S.one_mem
  have hO : IsOpen (K : Set (Ine (F := E) A)) :=
    Subgroup.isOpen_mono (H₁ := (a.ρ.comp (ineIncl h)).ker) (fun τ e => one τ e) a.smooth
  have hK : IsClosed ((K.map (Ine (F := E) A).subtype : Subgroup (G E Ω)) : Set (G E Ω)) :=
    (isClosed_Ine A).isClosedEmbedding_subtypeVal.isClosedMap _ (K.isClosed_of_isOpen hO)
  have hle : Subgroup.closure (insert γ (Wild E A : Set (G E Ω))) ≤ K.map (Ine (F := E) A).subtype := by
    rw [Subgroup.closure_le]
    rintro u (rfl | hu)
    · exact ⟨⟨u, hγ.1⟩, h1, rfl⟩
    · exact ⟨⟨u, Wild_le_Ine hu⟩, one _ (ha _ hu), rfl⟩
  obtain ⟨u, hu, e⟩ := closure_minimal (SetLike.coe_subset_coe.mpr hle) hK (hγ.2 σ.2)
  rwa [← Subtype.ext (a1 := u) (a2 := σ) e]
end UpperTheory.GalS
