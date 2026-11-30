-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.finrank_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:15.561127+00:00
-- url     : https://prove2.me/submissions/c1a96e92-e962-4091-afea-298bc07a74c2

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Theorems.hex_04.hex_5d.Thm_GlobalTheory_GoodCharsCompare_isInt
import Theorems.hex_46.hex_56.Thm_GlobalTheory_GoodCharsCompare_nodup_minpoly
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_GoodCharsCompare_rootsBar_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod g)) {y : Fbar g}
    (h : minpoly (ZMod g) M = minpoly (ZMod g) y) {k : ℕ} (hk : M.charpoly = minpoly (ZMod g) y ^ k)
    {z : Fbar g} (hz : z ∈ rootsBar (minpoly (ZMod g) y)) :
    Module.finrank (Fbar g) (Module.End.eigenspace (Matrix.toLin' (M.map (algebraMap (ZMod g) (Fbar g)))) z) = k := by
  classical
  haveI : NeZero g := ⟨(Fact.out : g.Prime).ne_zero⟩
  have hm : aeval (Matrix.toLin' (M.map (algebraMap (ZMod g) (Fbar g))))
      ((minpoly (ZMod g) y).map (algebraMap (ZMod g) (Fbar g))) = 0 := by
    have h1 := minpoly.aeval (ZMod g) M
    rw [h] at h1
    have h2 : aeval (M.map (algebraMap (ZMod g) (Fbar g))) (minpoly (ZMod g) y) = 0 := by
      have := aeval_algHom_apply (Algebra.ofId (ZMod g) (Fbar g)).mapMatrix M (minpoly (ZMod g) y)
      rw [h1, map_zero] at this
      exact this
    have h3 := aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := Fbar g) (n := ι)) (M.map (algebraMap (ZMod g) (Fbar g)))
      ((minpoly (ZMod g) y).map (algebraMap (ZMod g) (Fbar g)))
    rw [aeval_map_algebraMap (Fbar g) (M.map (algebraMap (ZMod g) (Fbar g))), h2, map_zero] at h3
    exact h3
  have hss := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (PerfectField.separable_of_irreducible (minpoly.irreducible (isInt y))).map.squarefree hm
  rw [← hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq,
    Matrix.charpoly_toLin', Matrix.charpoly_map, ← count_roots]
  change Multiset.count z (rootsBar M.charpoly) = k
  rw [hk, rootsBar_pow, Multiset.count_nsmul, Multiset.count_eq_one_of_mem (nodup_minpoly y) hz, mul_one]
end GlobalTheory.GoodCharsCompare
