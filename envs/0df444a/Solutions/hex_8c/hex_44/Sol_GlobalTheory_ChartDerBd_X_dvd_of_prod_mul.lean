-- Prove2me | solution 1 for GlobalTheory.ChartDerBd.X_dvd_of_prod_mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:21:08.572569+00:00
-- url     : https://prove2.me/submissions/27a1cf4e-a2a2-43ea-a781-5cb2202c8e08

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_fe.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricChartDerivationBoundaryParamMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartDerBd
theorem _root_.solution {σ K : Type} [Field K] {Idx : Type} (f : Idx → σ) {s : σ}
    (S : Finset Idx) (hS : ∀ j ∈ S, f j ≠ s) {g : MvPowerSeries σ K}
    (h : MvPowerSeries.X s ∣ (∏ j ∈ S, MvPowerSeries.X (f j)) * g) : MvPowerSeries.X s ∣ g := by
  have key : ∀ (t : σ), t ≠ s → ∀ g : MvPowerSeries σ K,
      MvPowerSeries.X s ∣ MvPowerSeries.X t * g → MvPowerSeries.X s ∣ g := by
    intro t hst g h
    rw [MvPowerSeries.X_dvd_iff] at h ⊢
    intro m hm
    have hm' : ((m + Finsupp.single t 1 : σ →₀ ℕ)) s = 0 := by simp [hm, Finsupp.single_apply, hst]
    have h1 := h _ hm'
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul] at h1
    simpa using h1
  classical
  revert g
  induction S using Finset.induction_on with
  | empty => intro g h; simpa using h
  | insert j S hj ih =>
    intro g h
    rw [Finset.prod_insert hj, _root_.mul_assoc] at h
    have h2 := key _ (hS j (Finset.mem_insert_self _ _)) _ h
    apply ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
    exact h2
