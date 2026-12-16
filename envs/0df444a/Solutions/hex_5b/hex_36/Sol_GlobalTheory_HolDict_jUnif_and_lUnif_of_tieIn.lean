-- Prove2me | solution 1 for GlobalTheory.HolDict.jUnif_and_lUnif_of_tieIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:34:32.003955+00:00
-- url     : https://prove2.me/submissions/7d75c5c8-5750-4cde-addc-af925651b790

import Mathlib
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormReadingsIndependentSpanningAllEmbeddingsStatement
import Definitions.hex_96.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationRowCoreFormsOfGeometricActionStatement
import Definitions.hex_9a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastPosOfKapIs
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JUnifAndLUnifOfTieIn
import Theorems.hex_76.hex_42.Thm_GlobalTheory_HolDict_lastPos_of_kapIs
import Theorems.hex_70.hex_2d.Thm_GlobalTheory_T_cuspFormReadings_independent_spanning_all_embeddings
import Theorems.hex_82.hex_a8.Thm_GlobalTheory_T_uniformisationRow_coreForms_of_geometricAction
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict
namespace GlobalTheory.HolDict
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Mem.Vol.FiniteVolume₂ → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec), R.toLevCh.Is A.μ0 → R.IsModels → TieIn T R κ v₀ → T.pb = R.C.P.pb → 8 * D.R.f * D.R.r + 4 ≤ D.R.nV → JUnif T R κ v₀ ∧ (GeoAct T R κ v₀ → (topR T R κ v₀).LUnif) := by
  intro h1 h2 D G _ _ Pl0 T0 A T _ R κ v₀ hL hM hT hpb hnV
  have hlp := GlobalTheory.HolDict.lastPos_of_kapIs D κ hT.kap
  exact ⟨GlobalTheory.T.cuspFormReadings_independent_spanning_all_embeddings h1 h2 D G Pl0 T0 A T R κ v₀ hL hM hT hpb hlp hnV,
    GlobalTheory.T.uniformisationRow_coreForms_of_geometricAction h1 h2 D G Pl0 T0 A T R κ v₀ hL hM hT hpb hlp hnV⟩
end GlobalTheory.HolDict
