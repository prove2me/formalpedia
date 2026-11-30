-- Prove2me | solution 1 for PositivityTheory.Xgn.sequence_ring_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:24:08.636583+00:00
-- url     : https://prove2.me/submissions/e1b106d6-3ea9-4a73-b4a5-2b082ef99401

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_2d.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdeal
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_3b.hex_98.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MemOfIsIntegralLoc
import Theorems.hex_a6.hex_d1.Thm_PositivityTheory_Xgn_SequenceRing_adjoin_int_le
import Theorems.hex_b6.hex_6f.Thm_PositivityTheory_Xgn_SequenceRing_adjoin_le_regAt
import Theorems.hex_ba.hex_31.Thm_PositivityTheory_Xgn_SequenceRing_mem_of_isIntegral
import Theorems.hex_2c.hex_1f.Thm_PositivityTheory_Xgn_SequenceRing_exists_div
import Theorems.hex_b8.hex_7d.Thm_PositivityTheory_Xgn_SequenceRing_mem_of_isIntegral_loc
import Theorems.hex_12.hex_64.Thm_PositivityTheory_Xgn_SequenceRing_exists_point
import Theorems.hex_fc.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_IntReg_mem_regAt_of_isIntegral_of_stalk
import Theorems.hex_5b.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_NormAt_exists_point
import Theorems.hex_db.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Num_ConstClosure_charZero_of_isArithVar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O₀ : Type) [CommRing O₀] (β : O₀ →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (d : ℕ), IsArithVar (mCoordIdeal y) (d + 1) → 0 < D.p + D.q → ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ (A : Type) [CommRing A] [Algebra A Ω] [IsIntegralClosure A ℤ Ω] (m : Ideal A) [m.IsPrime], (p : A) ∈ m → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω] [IsScalarTower A O Ω], ∀ (c' : ∀ k, J k), mseg y c' ≠ 0 → CharZero Ω ∧ IsNoetherianRing (CR O y c') ∧ IsIntegrallyClosed (CR O y c') ∧ IsFractionRing (CR O y c') Ω ∧ (∀ (q : Cpt 𝔐.ξ), InChart 𝔐.ξ (mseg y) c' q → (∀ o : O, algebraMap O Ω o ∈ regAt 𝔐.ξ q) → ∀ x ∈ CR O y c', x ∈ regAt 𝔐.ξ q) ∧ ∀ 𝔮 : Ideal (CR O y c'), 𝔮.IsPrime → ∃ q : Cpt 𝔐.ξ, InChart 𝔐.ξ (mseg y) c' q ∧ (∀ o : O, algebraMap O Ω o ∈ regAt 𝔐.ξ q) ∧ ∀ x : Ω, x ∈ regAt 𝔐.ξ q ↔ ∃ u v : CR O y c', v ∉ 𝔮 ∧ x * (v : Ω) = (u : Ω) := by
  intro E _ _ _ H D l Xo c O₀ _ β Y S Ω _ K _ _ J _ y 𝔐 d hV _ p _ _ A _ _ _ m _ _ O _ _ _ _ _ _ _ c' hc
  have T : CoordTie ℤ 𝔐.ξ (mseg y) := 𝔐.tie
  have hn : ∀ q : Cpt 𝔐.ξ, IsIntegrallyClosed (𝔐.X.presheaf.stalk q.1) := fun q => (𝔐.normal q.1).2
  have hA : ∀ a : A, algebraMap A Ω a ∈ Algebra.adjoin ℤ (Set.range fun j => mseg y j / mseg y c') := fun a =>
    (T.ring c' hc _).2 fun q _ => IntReg.mem_regAt_of_isIntegral_of_stalk _ _ _ _ T.gen (hn q) _
      ((IsIntegralClosure.isIntegral_iff (A := A) (R := ℤ)).2 ⟨a, rfl⟩)
  have hF : IsFractionRing (Algebra.adjoin O (Set.range fun j => mseg y j / mseg y c')) Ω :=
    IsFractionRing.of_field _ _ fun z => by
      obtain ⟨s, hs, h0, hz⟩ := PositivityTheory.Xgn.SequenceRing.exists_div T hc z
      exact ⟨⟨_, PositivityTheory.Xgn.SequenceRing.adjoin_int_le O _ hz⟩,
        ⟨_, PositivityTheory.Xgn.SequenceRing.adjoin_int_le O _ hs⟩, (mul_div_cancel_left₀ z h0).symm⟩
  have hN : IsNoetherianRing (Algebra.adjoin O (Set.range fun j => mseg y j / mseg y c')) := by
    haveI : Algebra.FiniteType O (Algebra.adjoin O (Set.range fun j => mseg y j / mseg y c')) :=
      (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    exact Algebra.FiniteType.isNoetherianRing O _
  have hI : IsIntegrallyClosed (Algebra.adjoin O (Set.range fun j => mseg y j / mseg y c')) :=
    (isIntegrallyClosed_iff Ω).2 fun {a} ha =>
      ⟨⟨a, PositivityTheory.Xgn.SequenceRing.mem_of_isIntegral_loc m O _ hA
        (fun _ h => PositivityTheory.Xgn.SequenceRing.mem_of_isIntegral T hn hc h) ha⟩, rfl⟩
  exact ⟨ConstClosure.charZero_of_isArithVar hV, hN, hI, hF,
    fun q hq hO x hx => PositivityTheory.Xgn.SequenceRing.adjoin_le_regAt O q hq hO hx,
    fun 𝔮 h𝔮 => PositivityTheory.Xgn.SequenceRing.exists_point m O T hc hA 𝔮 h𝔮⟩
end PositivityTheory.Xgn
