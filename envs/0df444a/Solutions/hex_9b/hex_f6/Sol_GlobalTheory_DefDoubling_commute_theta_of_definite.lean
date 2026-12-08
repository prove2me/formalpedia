-- Prove2me | solution 1 for GlobalTheory.DefDoubling.commute_theta_of_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:43:44.075155+00:00
-- url     : https://prove2.me/submissions/843d8208-3967-4255-91cf-70f9d2e6bdef

import Mathlib
import Definitions.hex_a0.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsRationalDblCoord_fc0d7e7d8715338f
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
import Definitions.hex_7d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemLatHatOfFinOne
import Theorems.hex_fb.hex_e8.Thm_GlobalTheory_DefiniteCartan_eq_one_of_hasSig
import Theorems.hex_ee.hex_f0.Thm_GlobalTheory_DefiniteStab_eq_neg_one_of_hasSig
import Theorems.hex_2f.hex_19.Thm_GlobalTheory_FinWeil_IsHeis_neg_right
import Theorems.hex_8b.hex_00.Thm_GlobalTheory_WeylGL_cartan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cont
open GlobalTheory GlobalTheory.DefDoubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.DefDoubling
theorem _root_.solution {σ : E →ₐ[F] E} {B : Base F E} {n : ℕ} {X : Spc F E n}
    (hX : X.IsHerm σ B n 0 ∨ X.IsHerm σ B 0 n) (w : InfinitePlace F) (A : Matrix (Fin n) (Fin n) ℂ) :
    Commute A (X.θ w) := by
  rcases hX with h | h
  · rw [GlobalTheory.DefiniteCartan.eq_one_of_hasSig (h.sig w) (h.cartan w)]
    exact Commute.one_right A
  · rw [GlobalTheory.DefiniteStab.eq_neg_one_of_hasSig (h.sig w) (h.cartan w)]
    exact (Commute.one_right A).neg_right
end GlobalTheory.DefDoubling
