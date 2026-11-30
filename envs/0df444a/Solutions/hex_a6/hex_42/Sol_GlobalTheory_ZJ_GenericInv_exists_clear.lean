-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericInv.exists_clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:35:16.097649+00:00
-- url     : https://prove2.me/submissions/871916e9-71c1-46e5-8b2f-372e4701c6d0

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct
namespace GlobalTheory.ZJ.GenericInv
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {A A' : CommRingCat.{0}}
    {a : CommRingCat.of R ⟶ A} {p : A ⟶ A'} {q : CommRingCat.of (FractionRing R) ⟶ A'}
    (h : IsPushout a (CommRingCat.ofHom (algebraMap R (FractionRing R))) p q) (u : A') :
    ∃ (s : R) (x : A), s ≠ 0 ∧ p.hom (a.hom s) * u = p.hom x := by
  have hw : ∀ s, p.hom (a.hom s) = q.hom (algebraMap R (FractionRing R) s) :=
    fun s => congrArg (fun k => k.hom s) h.w
  have hu := (CommRingCat.closure_range_union_range_eq_top_of_isPushout h).ge (Subring.mem_top u)
  induction hu using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨1, x, one_ne_zero, by simp⟩
    · obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors R) (S := FractionRing R) z
      refine ⟨s, a.hom r, nonZeroDivisors.ne_zero s.2, ?_⟩
      rw [hw, hw, ← map_mul, _root_.mul_comm, hz]
  | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
  | one => exact ⟨1, 1, one_ne_zero, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨s, x, hs, e⟩ := hy
    obtain ⟨s', x', hs', e'⟩ := hz
    refine ⟨s * s', a.hom s' * x + a.hom s * x', mul_ne_zero hs hs', ?_⟩
    simp only [map_mul, map_add, ← e, ← e']
    ring
  | neg y _ hy =>
    obtain ⟨s, x, hs, e⟩ := hy
    exact ⟨s, -x, hs, by rw [map_neg, ← e, mul_neg]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨s, x, hs, e⟩ := hy
    obtain ⟨s', x', hs', e'⟩ := hz
    refine ⟨s * s', x * x', mul_ne_zero hs hs', ?_⟩
    simp only [map_mul, ← e, ← e']
    ring
end GlobalTheory.ZJ.GenericInv
