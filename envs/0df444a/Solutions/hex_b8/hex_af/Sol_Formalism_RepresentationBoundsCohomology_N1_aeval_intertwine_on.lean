-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.aeval_intertwine_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:07:08.122987+00:00
-- url     : https://prove2.me/submissions/8e804e1b-519b-429f-9558-e2656128cd42

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_86.hex_5f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_MemCoboundariesOfIsOneCoboundary
import Definitions.hex_c1.hex_e2.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_GammaStableOfGammaQUnitHolds
import Definitions.hex_c5.hex_1f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_DiffOneSmulOfTower
import Definitions.hex_9a.hex_89.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_AffineLineLocalAcyclicityOfStrictHenselianPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
variable {O : Type} [CommRing O] {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M']
  [Module O M']
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution (T : Submodule O M) (f : M →ₗ[O] M') (g : M →ₗ[O] M)
    (g' : M' →ₗ[O] M') (hT : ∀ d ∈ T, g d ∈ T) (h : ∀ d ∈ T, f (g d) = g' (f d))
    (q : Polynomial O) (d : M) (hd : d ∈ T) :
    f (Polynomial.aeval g q d) = Polynomial.aeval g' q (f d) := by
  have hpow : ∀ (n : ℕ) (d : M), d ∈ T → f ((g ^ n) d) = (g' ^ n) (f d) := by
    intro n
    induction n with
    | zero => intro d _; simp
    | succ n ih =>
      intro d hd
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih _ (hT d hd), h d hd]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      map_smul, hpow n d hd]
end Formalism.RepresentationBoundsCohomology.N1
