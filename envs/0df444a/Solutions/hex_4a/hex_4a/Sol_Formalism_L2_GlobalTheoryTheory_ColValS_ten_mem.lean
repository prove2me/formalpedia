-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.ten_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:34:51.130101+00:00
-- url     : https://prove2.me/submissions/6ba810f4-2fdb-4b21-a987-b43c6b68ed1d

import Definitions.hex_d0.hex_ad.Def_Formalism_LocalToGlobal_GlobalTheory_ElemZeroZeroMulApply
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
import Theorems.hex_a1.hex_5f.Thm_P2M_Formalism_L2_GlobalTheoryTheory_ColValS_prod_mem_prod__ffe23ab0f2ca
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.GradedWeylDivisibility
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) {Tau : Type} [Fintype Tau] (w : Pl.Pl) {n : ℕ}
  (lam : Tau → DomWeight n)
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution {F : Tau → MvPolynomial (Fin n × Fin n) LL}
    (hF : ∀ τ, F τ ∈ wO (intW Pl w) n (lam τ).natW) : Formalism.MainNotions.flipTwoThree.ten F ∈ isO Pl w lam := by
  classical
  have h1 : ∀ τ, MvPolynomial.rename (Prod.mk τ) (F τ) ∈ Submodule.span (intW Pl w)
      ((fun g => MvPolynomial.rename (Prod.mk τ) (MvPolynomial.map (Int.castRingHom LL) g)) ''
        (delSq ℤ n (lam τ) : Set (MvPolynomial (Fin n × Fin n) ℤ))) := by
    intro τ
    have hF' := hF τ
    unfold wO at hF'
    revert hF'
    generalize F τ = x0
    intro hF'
    induction hF' using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨g, hg, rfl⟩ := hq
      exact Submodule.subset_span ⟨g, hg, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [Subring.smul_def, map_smul]
      exact Submodule.smul_mem _ c hx
  have h2 := prod_mem_prod' Finset.univ _ _ (fun τ _ => h1 τ)
  rw [Submodule.prod_span] at h2
  refine (Submodule.span_le.2 ?_ : _ ≤ isO Pl w lam) h2
  intro a ha
  rw [Set.mem_finset_prod] at ha
  obtain ⟨g, hg, rfl⟩ := ha
  choose h hh hgh using fun τ => hg (Finset.mem_univ τ)
  have e : ∏ τ ∈ Finset.univ, g τ =
      (1 : LL) • Formalism.MainNotions.flipTwoThree.ten (fun τ => MvPolynomial.map (Int.castRingHom LL) (h τ)) := by
    rw [one_smul]
    unfold Formalism.MainNotions.flipTwoThree.ten
    refine Finset.prod_congr rfl (fun τ _ => ?_)
    exact (hgh τ).symm
  rw [e]
  show _ ∈ Formalism.MainNotions.flipTwoThree.IntSpanAtG Pl w lam
  unfold Formalism.MainNotions.flipTwoThree.IntSpanAtG
  exact AddSubgroup.subset_closure ⟨1, h, (intW Pl w).one_mem, hh, rfl⟩
end Formalism.L2.GlobalTheoryTheory.ColValS
