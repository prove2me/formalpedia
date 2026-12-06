-- Prove2me | solution 1 for P2M_GlobalTheory_ThK_PolynomialMatching_I__sum_63329d5fec55
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:34:27.030071+00:00
-- url     : https://prove2.me/submissions/4614de85-b742-491d-9ecb-b8a7cb7bed51

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_dc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchIff
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PolynomialMatching
open scoped TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
theorem solution {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
    (hT : IsTriple B G X om om') {ι : Type} (s : Finset ι) (Ψ : ι → (Fin a' × Fin (a + a') → AF F) → ℂ)
    (hΨ : ∀ j ∈ s, Ψ j ∈ schA F (Fin a' × Fin (a + a'))) (hc : ∀ j ∈ s, G.M'.Conv om' (Ψ j)) (h : UA σ G.W.J) :
    G.M'.I om' (∑ j ∈ s, Ψ j) h = ∑ j ∈ s, G.M'.I om' (Ψ j) h := by
  have e : ∀ g, theta om' (∑ j ∈ s, Ψ j) g h = ∑ j ∈ s, theta om' (Ψ j) g h := by
    intro g
    simp only [theta, map_sum]
    have hm : ∀ j ∈ s, om' (g, h) (Ψ j) ∈ schA F (Fin a' × Fin (a + a')) :=
      fun j hj => hT.weil'.isUSplitting.pres _ _ (hΨ j hj)
    induction s using Finset.induction_on with
    | empty => simp [thetaSum]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk,
        thetaSum_add F (hm k (Finset.mem_insert_self _ _)) (Submodule.sum_mem _ fun j hj => hm j (Finset.mem_insert_of_mem hj)),
        ih (fun j hj => hΨ j (Finset.mem_insert_of_mem hj)) (fun j hj => hc j (Finset.mem_insert_of_mem hj))
          (fun j hj => hm j (Finset.mem_insert_of_mem hj))]
  simp only [Model.I, e]
  exact integral_finset_sum s fun j hj => hc j hj h
