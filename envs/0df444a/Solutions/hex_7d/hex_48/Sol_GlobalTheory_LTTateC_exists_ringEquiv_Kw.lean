-- Prove2me | solution 1 for GlobalTheory.LTTateC.exists_ringEquiv_Kw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:49.689837+00:00
-- url     : https://prove2.me/submissions/1b5d5e93-6e27-4082-a377-3342a7447222

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_30.hex_fb.Thm_GlobalTheory_LTTateC_isClosed_range
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.BasicNotions.Examples₂.LB GlobalTheory.LocDict
open Filter Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime] {w : HeightOneSpectrum (𝓞 E)}
variable {Ω : Type} [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
namespace GlobalTheory.LTTateC
theorem _root_.solution (Bw : LocBridge l E Ω Gw O) (j : w.adicCompletion E →+* Om l) (hj : Continuous j)
    (hjE : ∀ x : E, j (algebraMap E _ x) = Bw.j (algebraMap E Ω x)) :
    ∃ k : w.adicCompletion E ≃+* ↥Bw.Kw.1, ∀ x, ((k x : ↥Bw.Kw.1) : Om l) = j x := by
  haveI := Bw.Kw.2
  have hcl : IsClosed (Bw.Kw.1 : Set (Om l)) := Bw.Kw.1.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  have hmem : ∀ x, j x ∈ Bw.Kw.1 := fun x =>
    (HeightOneSpectrum.denseRange_algebraMap E w).induction_on (p := fun x => j x ∈ Bw.Kw.1) x
      (hcl.preimage hj) fun y => by rw [hjE]; exact Bw.j_E y
  refine ⟨RingEquiv.ofBijective (j.codRestrict Bw.Kw.1 hmem) ⟨RingHom.injective _, fun y => ?_⟩, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : (y : Om l) ∈ Set.range j := by
    refine closure_minimal ?_ (isClosed_range j hj) (Bw.j_dense y.2)
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hjE x⟩
  exact ⟨x, Subtype.ext hx⟩
end GlobalTheory.LTTateC
