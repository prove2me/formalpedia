-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SPartTensor.sPartOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:04:40.939062+00:00
-- url     : https://prove2.me/submissions/0df34bcf-53ca-41f0-b5bc-c5c2b4166fdd

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Theorems.hex_3a.hex_b7.Thm_GlobalTheory_CompanionTheory_SPartTensor_rTensor_includeRight
import Theorems.hex_63.hex_9f.Thm_P2M_GlobalTheory_CompanionTheory_SPartTensor_rTensor_lTensor_comm__604bb3aeb445
import Theorems.hex_31.hex_c2.Thm_GlobalTheory_CompanionTheory_SPartTensor_tQ_sigR
import Theorems.hex_07.hex_c6.Thm_GlobalTheory_CompanionTheory_SPartTensor_rTensor_rTensor_of_rightInverse
import Theorems.hex_47.hex_79.Thm_GlobalTheory_CompanionTheory_SPartTensor_tQ_tP
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_CompanionTheory_SPartTensor_tQ_mul
import Theorems.hex_f4.hex_93.Thm_GlobalTheory_CompanionTheory_SPartTensor_pS_sS
import Theorems.hex_78.hex_19.Thm_GlobalTheory_CompanionTheory_SPartTensor_sS_mul
import Theorems.hex_10.hex_00.Thm_GlobalTheory_CompanionTheory_SPartTensor_sS_pS
import Theorems.hex_7a.hex_41.Thm_GlobalTheory_CompanionTheory_SPartTensor_evInf_sS_one
import Theorems.hex_d3.hex_e2.Thm_GlobalTheory_CompanionTheory_SPartTensor_evFin_sS_one_mem
import Theorems.hex_38.hex_39.Thm_GlobalTheory_CompanionTheory_SPartTensor_evFin_sS_one_not

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SPartTensor
namespace GlobalTheory.CompanionTheory.SPartTensor
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (e : AF F ⊗[F] E)
    (hinj : ∀ a : AF F ⊗[F] E, (∀ w, compInf F E w a = 0) → (∀ v, compFin F E v a = 0) → a = 0)
    (h1 : ∀ w, compInf F E w e = 1) (h2 : ∀ v ∈ S, compFin F E v e = 1) (h3 : ∀ v, v ∉ S → compFin F E v e = 0) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (_ : IsArtinianRing R) (_ : IsReduced R)
      (P : AF F ⊗[F] E →+* R ⊗[F] E) (Q : R ⊗[F] E →+ AF F ⊗[F] E),
      (∀ x, P (inclR (F := F) (AF F) x) = inclR R x) ∧ (∀ x, P (sigR (AF F) σ x) = sigR R σ (P x)) ∧
      (∀ y, Q (sigR R σ y) = sigR (AF F) σ (Q y)) ∧ (∀ y, P (Q y) = y) ∧ (∀ x, Q (P x) = e * x) ∧
      ∀ y y', Q (y * y') = Q y * Q y' := by
  have hE : e = (sS S 1 : AF F) ⊗ₜ[F] (1 : E) := by
    rw [← sub_eq_zero]
    refine hinj _ (fun w => ?_) (fun v => ?_)
    · rw [RingHom.map_sub, h1 w, sub_eq_zero]
      change (1 : _) = evInf F w (sS S 1) ⊗ₜ[F] (1 : E)
      rw [evInf_sS_one]; rfl
    · rw [RingHom.map_sub, sub_eq_zero]
      change _ = evFin F v (sS S 1) ⊗ₜ[F] (1 : E)
      by_cases h : v ∈ S
      · rw [h2 v h, evFin_sS_one_mem h]; rfl
      · rw [h3 v h, evFin_sS_one_not h, TensorProduct.zero_tmul]
  haveI : IsArtinianRing (Ainf F) := inferInstanceAs (IsArtinianRing (∀ v : InfinitePlace F, v.Completion))
  haveI : IsReduced (Ainf F) := inferInstanceAs (IsReduced (∀ v : InfinitePlace F, v.Completion))
  refine ⟨RS S, inferInstance, inferInstance, inferInstance, inferInstance, tP (pS S), tQ (sS S),
    rTensor_includeRight _, rTensor_lTensor_comm₂ _ _, tQ_sigR _ _, rTensor_rTensor_of_rightInverse _ _ pS_sS, fun x => ?_, tQ_mul _ sS_mul⟩
  rw [hE]
  exact tQ_tP _ _ _ sS_pS x
end GlobalTheory.CompanionTheory.SPartTensor
