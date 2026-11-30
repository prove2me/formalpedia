-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isFockProj_projQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:00:47.042433+00:00
-- url     : https://prove2.me/submissions/5b2c2e4e-4646-49da-aa68-fb9c02442970

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_11.hex_65.Thm_Formalism_MainNotions_G_Joints_DecSys_projQ_eq
import Theorems.hex_0b.hex_90.Thm_Formalism_MainNotions_G_Joints_fock_sum_left
import Theorems.hex_b9.hex_c3.Thm_Formalism_MainNotions_G_Joints_fock_sum_right
import Theorems.hex_8e.hex_07.Thm_Formalism_MainNotions_G_Joints_e_mem_Pol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι)
variable {e : (Fin r → ℤ) → Module.End K (MvPolynomial (ι × Fin r) K)}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (sys : DecSys (fun mu => isoSub (glOps K r LL S) mu) e)
    (hV2 : ∀ (G : MvPolynomial (ι × Fin r) K) (th : ℤ),
      (th : WithTop ℤ) ≤ valS LL S G ↔ ∀ mu, e mu G ≠ 0 → th ≤ mu (lastIdx r))
    (hself : ∀ mu (F G : MvPolynomial (ι × Fin r) K), fock (e mu F) G = fock F (e mu G)) (d : ι → ℕ) (th : ℤ) :
    Formalism.MainNotions.PlaneGramData.IsFockProj d (Formalism.MainNotions.PlaneGramData.AK (K := K) (r := r) LL S d th)
      (sys.projQ fun mu => th ≤ mu (lastIdx r)) := by
  refine ⟨fun F hF => ?_, fun F hF hU => ?_, fun F hF G hG => ?_⟩
  · obtain ⟨T, hT⟩ := sys.cover F
    have hP : sys.projQ (fun mu => th ≤ mu (lastIdx r)) F ∈ Pol K r d := by
      rw [sys.projQ_eq _ hT]
      exact Submodule.sum_mem _ fun mu _ => e_mem_Pol LL S sys d mu F hF
    refine ⟨hP, hP, ?_⟩
    show ((th : ℤ) : WithTop ℤ) ≤ valS LL S _
    rw [hV2]
    intro mu hne
    by_contra hQ
    apply hne
    rw [sys.projQ_eq _ hT, map_sum]
    exact Finset.sum_eq_zero fun nu hnu =>
      sys.e_e_ne (fun hh : nu = mu => hQ (hh ▸ (Finset.mem_filter.1 hnu).2)) F
  · obtain ⟨T, hT⟩ := sys.cover F
    rw [sys.projQ_eq _ hT, Finset.sum_filter_of_ne]
    · exact hT.symm
    · intro mu _ hne
      exact (hV2 F th).1 hU.2 mu hne
  · obtain ⟨T, h1, h2⟩ := sys.cover2 F G
    rw [sys.projQ_eq _ h1, sys.projQ_eq _ h2, fock_sum_left, fock_sum_right]
    exact Finset.sum_congr rfl fun mu _ => hself mu F G
end Formalism.MainNotions.G.Joints
