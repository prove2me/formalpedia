-- Prove2me | solution 1 for GlobalTheory.CsdTempered.hasInfChar_of_isRegAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:42:35.429775+00:00
-- url     : https://prove2.me/submissions/77a5e51c-c76f-4cda-b6b7-6052a808fa35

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
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at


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
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ} (ha : 2 ≤ a) {π : CuspSub E a}
    (hr : (CG.mk π).IsRegAlg) (τ : E →+* ℂ) : ∃ m, π.HasInfChar τ m := by
  by_contra hn
  have hn' : ¬ ∃ m, (CG.mk π).HasInfChar τ m := hn
  have h1 := (hr τ).1
  rw [CG.infChar, dif_neg hn'] at h1
  rw [Multiset.nodup_iff_count_le_one] at h1
  have h2 := h1 0
  rw [Multiset.count_replicate_self] at h2
  omega
end GlobalTheory.CsdTempered
