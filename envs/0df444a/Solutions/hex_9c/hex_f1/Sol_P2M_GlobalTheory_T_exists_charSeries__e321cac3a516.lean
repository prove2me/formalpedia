-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_charSeries__e321cac3a516
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:36:14.007026+00:00
-- url     : https://prove2.me/submissions/9cf46be9-d1d0-456a-b5f6-ad9cfd97dbeb

import Mathlib
import Definitions.hex_d8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharSeries
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_51.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharSeriesStatement
import Theorems.hex_40.hex_3d.Thm_GlobalTheory_CEval_eval_unique
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_CEval_isEval_comp
import Theorems.hex_c1.hex_48.Thm_GlobalTheory_CEval_isHausdorff_of_projective
import Theorems.hex_d7.hex_cf.Thm_GlobalTheory_Limits_exists_unique_of_compatible
import Theorems.hex_bb.hex_9d.Thm_GlobalTheory_PDiv_dual_mulBy
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Modules
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]
end Modules
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Algebra
variable {R C C' : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid C'] [Module R C'] [Coalgebra R C']
end Algebra
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Modules
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]
end Modules
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Modules
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]
end Modules
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Modules
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]
end Modules
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Modules
variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]
end Modules
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Points
variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [Module.Finite R C] [Module.Projective R C]
end Points
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Map
variable {R H K L : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Module.Finite R H]
  [Module.Projective R H] [Semiring K] [Bialgebra R K] [Module.Finite R K] [Module.Projective R K]
  [Semiring L] [Bialgebra R L] [Module.Finite R L] [Module.Projective R L]
end Map
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra HopfAlgebra WithConv
namespace GlobalTheory
namespace CartierDual
section Map
variable {R H K L : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Module.Finite R H]
  [Module.Projective R H] [Semiring K] [Bialgebra R K] [Module.Finite R K] [Module.Projective R K]
  [Semiring L] [Bialgebra R L] [Module.Finite R L] [Module.Projective R L]
end Map
end CartierDual
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Char
section Level
variable (O) (A : Type) [CommRing A] [Bialgebra O A] [IsCocomm O A] [Module.Finite O A]
  [Module.Projective O A]
variable {O A}
omit [IsCocomm O A]
end Level
end Char
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Char
section Level
variable (O) (A : Type) [CommRing A] [Bialgebra O A] [IsCocomm O A] [Module.Finite O A]
  [Module.Projective O A]
variable {O A}
omit [IsCocomm O A]
end Level
end Char
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Char
variable {G H : PDivGroup p O}
end Char
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Tate
variable {G H K : PDivGroup p O} {B B' : Type} [CommRing B] [Algebra O B] [CommRing B']
  [Algebra O B']
namespace TateOver
end TateOver
end Tate
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Char
variable {G H : PDivGroup p O}
end Char
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
namespace GlobalTheory.PDiv
section Conv
variable {R A B C D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable [Bialgebra R A] [Bialgebra R B] [Bialgebra R C] [Bialgebra R D]
end Conv
end GlobalTheory.PDiv
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Basic
variable (G : PDivGroup p O)
end Basic
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Basic
variable (G : PDivGroup p O)
end Basic
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Dual
variable (G : PDivGroup p O)
end Dual
end PDivGroup
end GlobalTheory
end
end
section
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv Module CategoryTheory
namespace GlobalTheory
open PDiv
namespace PDivGroup
attribute [local instance] commRing hopf cocomm finite projective
variable {p : ℕ} {O : Type} [CommRing O]
section Char
variable {G H : PDivGroup p O}
end Char
end PDivGroup
end GlobalTheory
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog.Chart
variable {p : ℕ} {O : Type} [CommRing O] [IsHausdorff (Ideal.span {(p : O)}) O]
  {G : PDivGroup p O} {d : ℕ}
theorem counit_ev (c : Chart G d) (n : ℕ) (f : MvPowerSeries (Fin d) O) :
    Coalgebra.counit (R := O) (c.ev n f) = constantCoeff f := by
  let E₂ : MvPowerSeries (Fin d) O →ₐ[O] O :=
    { (constantCoeff : MvPowerSeries (Fin d) O →+* O) with
      commutes' := fun r => by
        show constantCoeff (algebraMap O (MvPowerSeries (Fin d) O) r) = r
        rw [← c_eq_algebraMap]; simp }
  have h := GlobalTheory.CEval.isEval_comp p (c.isEval n) (Bialgebra.counitAlgHom O (G.A n))
  have h₁ : IsEval p (fun _ : Fin d => (0 : O))
      ((Bialgebra.counitAlgHom O (G.A n)).comp (c.ev n)) := by
    convert h using 2 with i
    exact (c.aug n i).symm
  have h₂ : IsEval p (fun _ : Fin d => (0 : O)) E₂ := by
    refine ⟨fun i => by simp [E₂], fun m => ⟨1, fun g hg => ?_⟩⟩
    have : constantCoeff g = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hg 0 (by simp)
    show (p : O) ^ m ∣ constantCoeff g
    rw [this]
    exact dvd_zero _
  exact congrArg (fun E : MvPowerSeries (Fin d) O →ₐ[O] O => E f)
    (GlobalTheory.CEval.eval_unique p (fun _ => (0 : O)) _ _ h₁ h₂)
end GlobalTheory.QLog.Chart
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog.Chart
variable {p : ℕ} {O : Type} [CommRing O] [IsHausdorff (Ideal.span {(p : O)}) O]
  {G : PDivGroup p O} {d : ℕ}
theorem res_ev (c : Chart G d) (n : ℕ) (f : MvPowerSeries (Fin d) O) :
    G.res n (c.ev (n + 1) f) = c.ev n f := by
  haveI : IsHausdorff (Ideal.span {(p : G.A n)}) (G.A n) :=
    GlobalTheory.CEval.isHausdorff_of_projective (O := O) p
  have h := GlobalTheory.CEval.isEval_comp p (c.isEval (n + 1)) (G.res n : G.A (n + 1) →ₐ[O] G.A n)
  have h' : IsEval p (c.x n) ((G.res n : G.A (n + 1) →ₐ[O] G.A n).comp (c.ev (n + 1))) := by
    convert h using 2 with i
    exact (c.res n i).symm
  exact congrArg (fun E : MvPowerSeries (Fin d) O →ₐ[O] G.A n => E f)
    (GlobalTheory.CEval.eval_unique p (c.x n) _ _ h' (c.isEval n))
end GlobalTheory.QLog.Chart
end
end
section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QLog
theorem exists_charSeries : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (χ : G.dual.Tate), ∃ u : MvPowerSeries (Fin d) O, constantCoeff u = 1 ∧ ∀ n, c.ev n u = charElem χ n := by
  intro p _ O _ _ _ G d c χ
  haveI : ∀ n, IsHausdorff (Ideal.span {(p : G.A n)}) (G.A n) := fun n =>
    GlobalTheory.CEval.isHausdorff_of_projective (O := O) p
  obtain ⟨u, hu⟩ := (GlobalTheory.Limits.exists_unique_of_compatible p O (Fin d) G.A
    (fun n => (G.res n : G.A (n + 1) →ₐ[O] G.A n)) c.x c.ev c.isEval
    (fun n f => c.res_ev n f) c.ker).2 c.surj (charElem χ) (fun n => res_charElem χ n)
  refine ⟨u, ?_, hu⟩
  rw [← c.counit_ev 0 u, hu 0]
  exact (isGroupLikeElem_charElem χ 0).counit_eq_one
end GlobalTheory.QLog
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (χ : G.dual.Tate), ∃ u : MvPowerSeries (Fin d) O, constantCoeff u = 1 ∧ ∀ n, c.ev n u = charElem χ n := by
  first | exact @GlobalTheory.QLog.exists_charSeries | exact GlobalTheory.QLog.exists_charSeries | (intros; apply GlobalTheory.QLog.exists_charSeries <;> assumption)
