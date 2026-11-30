-- Prove2me | solution 1 for OAI.ComplexCancellation.AffineModification.piece_odd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T21:13:07.802833+00:00
-- url     : https://prove2.me/submissions/56681609-60c0-4aa2-a850-a8a8ba011ebe

-- Generated from openai/math@1581d4c lean/OAI/Algebra/AffineCancellation/ModificationGrading.lean:L87-L105
-- (upload_full_project.md Phase 4): solution for node OAI.ComplexCancellation.AffineModification.piece_odd. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_f5.hex_4a.Def_ComplexCancellation
import Definitions.hex_43.hex_17.Def_OAI_Algebra_AffineCancellation_CylinderShift
import Definitions.hex_ec.hex_06.Def_OAI_Algebra_AffineCancellation_CylinderMaps
import Definitions.hex_5d.hex_12.Def_OAI_Algebra_AffineCancellation_Cylinder
import Definitions.hex_85.hex_9c.Def_OAI_Algebra_AffineCancellation_Dimension
import Definitions.hex_c5.hex_65.Def_OAI_Algebra_AffineCancellation_FactorDerivation
import Definitions.hex_74.hex_20.Def_OAI_Algebra_AffineCancellation_Orbit
import Definitions.hex_89.hex_b1.Def_OAI_Algebra_AffineCancellation_Order
import Definitions.hex_1e.hex_f6.Def_OAI_Algebra_AffineCancellation_LaurentDerivation
import Definitions.hex_5d.hex_ab.Def_OAI_Algebra_AffineCancellation_Clearing
import Definitions.hex_d5.hex_a8.Def_OAI_Algebra_AffineCancellation_GradedLND
import Definitions.hex_cc.hex_dd.Def_OAI_Algebra_AffineCancellation_QuotientGrading
import Definitions.hex_d8.hex_18.Def_OAI_Algebra_AffineCancellation_QuotientDerivation
import Definitions.hex_fa.hex_9a.Def_OAI_Algebra_AffineCancellation_Determinant
import Definitions.hex_78.hex_38.Def_OAI_Algebra_AffineCancellation_DeterminantRigidity
import Definitions.hex_f9.hex_bf.Def_OAI_Algebra_AffineCancellation_Quadric
import Definitions.hex_27.hex_75.Def_OAI_Algebra_AffineCancellation_Degeneration
import Definitions.hex_a8.hex_35.Def_OAI_Algebra_AffineCancellation_Rees
import Definitions.hex_d1.hex_70.Def_OAI_Algebra_AffineCancellation_ReesReduction
import Definitions.hex_99.hex_24.Def_OAI_Algebra_AffineCancellation_ReesDerivation
import Definitions.hex_44.hex_05.Def_OAI_Algebra_AffineCancellation_DegenerationGrading
import Definitions.hex_d2.hex_00.Def_OAI_Algebra_AffineCancellation_ReesGrading
import Definitions.hex_a7.hex_64.Def_OAI_Algebra_AffineCancellation_PositiveInvariant
import Definitions.hex_60.hex_4a.Def_OAI_Algebra_AffineCancellation_RelativeClearing
import Definitions.hex_45.hex_80.Def_OAI_Algebra_AffineCancellation_FractionDerivation
import Definitions.hex_d9.hex_f7.Def_OAI_Algebra_AffineCancellation_DifferentialSlice
import Definitions.hex_43.hex_1b.Def_OAI_Algebra_AffineCancellation_RationalSlice
import Definitions.hex_39.hex_1c.Def_OAI_Algebra_AffineCancellation_PolynomialSlice
import Definitions.hex_af.hex_92.Def_OAI_Algebra_AffineCancellation_Modification
import Definitions.hex_52.hex_6b.Def_OAI_Algebra_AffineCancellation_Bundle
import Definitions.hex_b1.hex_bc.Def_OAI_Algebra_AffineCancellation_ModificationGrading

-- ---- from OAI.Algebra.AffineCancellation.ModificationGrading ----
namespace OAI

noncomputable section

namespace ComplexCancellation.AffineModification
open MvPolynomial
variable (R : Type*) [CommRing R] (v : R)
attribute [local instance] MvPolynomial.weightedGradedAlgebra
lemma monomial_image (d : Fin 2 →₀ ℕ) (r : R) :
    π R v (monomial d r)=τ R v^(d 0)*V R v^(d 1)*algebraMap R (T R v) r := by
  rw [monomial_eq]
  simp only [map_mul,AlgHom.commutes,MvPolynomial.C_eq_algebraMap]
  rw [Finsupp.prod_fintype]
  · simp only [Fin.prod_univ_two,map_mul,map_pow,τ,V]
    ring
  · intro i
    simp
lemma weight_eq (d : Fin 2 →₀ ℕ) :
    Finsupp.weight weight d = 2*(d 1 : ℤ)-(d 0 : ℤ) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype]
  · simp [Fin.sum_univ_two,weight]
    ring
  · intro i
    simp
lemma monomial_reduction (i h m : ℕ) :
    τ R v^(i+2*m)*V R v^(h+m)=τ R v^i*V R v^h*algebraMap R (T R v) (v^m) := by
  rw [map_pow,← equation R v,pow_add,pow_add,pow_mul,mul_pow]
  ring
lemma piece_odd (n : ℕ) {r : T R v} (hr : r ∈ pieces R v (2*(n:ℤ)+1)) :
    ∃ s : R, r=τ R v*V R v^(n+1)*algebraMap R (T R v) s := by
  obtain ⟨p,hp,rfl⟩ := hr
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add p q hp hq ihp ihq =>
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    exact ⟨a+b,by rw [map_add,map_add,ha,hb,mul_add]⟩
  | monomial d a hd =>
    rw [weight_eq] at hd
    have hi : d 0=1+2*(d 1-(n+1)) := by omega
    have hh : d 1=(n+1)+(d 1-(n+1)) := by omega
    refine ⟨v^(d 1-(n+1))*a,?_⟩
    change π R v (monomial d a)=_
    rw [monomial_image,hi]
    conv_lhs => arg 1; arg 2; rw [hh]
    have he := monomial_reduction R v 1 (n+1) (d 1-(n+1))
    simpa only [pow_one,map_mul,mul_assoc] using congrArg (fun x => x*algebraMap R (T R v) a) he
end ComplexCancellation.AffineModification

end

end OAI

-- ---- platform node ----
open OAI OAI.ComplexCancellation OAI.ComplexCancellation.AffineModification
open MvPolynomial
attribute [local instance] MvPolynomial.weightedGradedAlgebra


theorem solution : type_of% @_root_.OAI.ComplexCancellation.AffineModification.piece_odd := @_root_.OAI.ComplexCancellation.AffineModification.piece_odd
