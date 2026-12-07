-- Prove2me | solution 1 for GlobalTheory.CsdTempered.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:13.450796+00:00
-- url     : https://prove2.me/submissions/a69fab50-d8b4-4c35-bd2a-b0d73b9ca923

import Mathlib
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_49.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiTempered_ce47a9e481d5e65e
import Definitions.hex_65.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TemperedProductOfSquareIntegrable_18c0854f52a74ae8
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_c8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisWeightEqDimSubOneStatement
import Definitions.hex_aa.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalComponentTempered
import Theorems.hex_f9.hex_30.Thm_GlobalTheory_CsdTempered_tempered_of_prime
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_06.hex_21.Thm_GlobalTheory_nonempty_padicAlgCl_ringEquiv_complex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CsdTempered
namespace GlobalTheory.CsdTempered
theorem _root_.solution : GlobalTheory.Published.GaloisRepOfPolarizedCuspidal → ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (a : ℕ), 2 ≤ a → ∀ π : CuspSub E a, (CG.mk π).IsRegAlg → π.IsCsd → ∀ (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (rc : IrrGL (w.adicCompletion E) → WD h), IsRec h rc → ∀ σ, π.IsLocComp w σ → (rc (IrrGL.of σ.ρ σ.smooth σ.irred)).tempered := by
  intro hG E Ω _ _ _ _ _ _ a ha π hr hc A w h rc hrc σ hσ
  by_cases h2 : ((2 : ℕ) : 𝓞 E) ∈ w.asIdeal
  · have h3 : ((3 : ℕ) : 𝓞 E) ∉ w.asIdeal := fun h3 => w.isPrime.ne_top <| by
      rw [Ideal.eq_top_iff_one]
      have e : ((3 : ℕ) : 𝓞 E) - ((2 : ℕ) : 𝓞 E) = 1 := by push_cast; ring
      rw [← e]
      exact w.asIdeal.sub_mem h3 h2
    obtain ⟨ι⟩ : Nonempty (Qbar 3 ≃+* ℂ) := GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex 3
    exact tempered_of_prime hG ha hr hc h hrc hσ 3 ι h3
  · obtain ⟨ι⟩ : Nonempty (Qbar 2 ≃+* ℂ) := GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex 2
    exact tempered_of_prime hG ha hr hc h hrc hσ 2 ι h2
end GlobalTheory.CsdTempered
