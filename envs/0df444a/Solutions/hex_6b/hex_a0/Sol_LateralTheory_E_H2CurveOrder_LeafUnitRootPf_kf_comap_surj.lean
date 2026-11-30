-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafUnitRootPf.kf_comap_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:48:20.632908+00:00
-- url     : https://prove2.me/submissions/b6ecb253-d460-4153-8dd6-25bdc937035f

import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafUnitRootPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.H2CurveOrder.LeafUnitRootPf
theorem _root_.solution (q : ℕ) [NeZero q] (b : Rˣ) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap R (AdjoinRoot (kf q b)))) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro p; exact (p.isPrime.ne_top (Subsingleton.elim _ _)).elim
  · let pb := AdjoinRoot.powerBasis' (kf_monic q b)
    have : Module.Free R (AdjoinRoot (kf q b)) := Module.Free.of_basis pb.basis
    have hd : 0 < pb.dim := by
      have : (kf q b).natDegree = q := natDegree_X_pow_sub_C
      change 0 < (kf q b).natDegree
      rw [this]; exact Nat.pos_of_ne_zero (NeZero.ne q)
    have : Nontrivial (AdjoinRoot (kf q b)) := nontrivial_of_ne _ _ (pb.basis.ne_zero ⟨0, hd⟩)
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat
end LateralTheory.E.H2CurveOrder.LeafUnitRootPf
