-- Prove2me | solution 1 for GlobalTheory.exists_prov_prescribed_points
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:07:14.660014+00:00
-- url     : https://prove2.me/submissions/0d9eb5f4-8102-4e67-8c15-7bbd2b319266

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_3c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLocalDataPrescribedPointsFlag
import Theorems.hex_50.hex_d6.Thm_Formalism_MainNotions_DIV_Inh_nonempty_coefficient_field
import Theorems.hex_52.hex_d2.Thm_GlobalTheory_PrescribedPoints_zeroLattice_laws
import Theorems.hex_65.hex_f9.Thm_GlobalTheory_PrescribedPoints_zeroLattice_subsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.MainNotions.DIV.Cons
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PrescribedPoints Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel
theorem solution :
    ∀ (D : D7) (Pt : ℕ → ℕ → Type) (fld : ∀ j p, Pt j p → ModuliIntegralCharts.CF p) (L : ∀ j p, Pt j p → LatB D.host.E), (∀ j p y, (∀ a b, (L j p y).beta a b = (L j p y).beta b a) ∧ (∀ a a' b, (L j p y).beta (a + a') b = (L j p y).beta a b + (L j p y).beta a' b) ∧ (∀ (x x' : 𝓞 D.host.E), (x' : D.host.E) = D.host.conj (x : D.host.E) → ∀ a b, (L j p y).beta (x • a) b = (L j p y).beta a (x' • b)) ∧ (∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℤ (L j p y).Y), ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ k, x i * x k * (L j p y).beta (b i) (b k)) ∧ ∃ ρ : ℕ, Module.finrank ℤ (L j p y).Y = 2 * D.R.f * ρ ∧ ρ ≤ (D.R.sigW j).1 ∧ ρ + (D.R.sigW j).1 ≤ D.R.r) → ∃ (P : ModuliIntegralCharts.Prov D) (dat : ℕ → P.Dat), ∀ j, 1 ≤ j → j < D.R.m → (P.rk (dat j) = D.R.r ∧ P.jj (dat j) = (D.R.sigW j).1) ∧ ∀ p y, ∃ η : (P.loc (dat j) p).Pt (P.loc (dat j) p).YY, (P.loc (dat j) p).fld η = fld j p y ∧ ∃ e : (P.loc (dat j) p).Ylat η ≃ₗ[𝓞 D.host.E] (L j p y).Y, ∀ a b, (L j p y).beta (e a) (e b) = (P.loc (dat j) p).be η a b := by
  intro D Pt fld L hL
  have hm := D.R.two_le_m
  have hk := D.R.m_add_three_le_k
  have hr : ∀ w : {j : ℕ // 1 ≤ j ∧ j < D.R.m}, 1 ≤ (D.R.sigW w.1).1 ∧ (D.R.sigW w.1).1 + 1 ≤ D.R.r := by
    rintro ⟨w, h1, h2⟩
    simp only [Formalism.BasicNotions.Ranks.sigW, Formalism.BasicNotions.Ranks.r]
    omega
  refine ⟨provWithPoints D {j : ℕ // 1 ≤ j ∧ j < D.R.m} (fun _ => D.R.r) (fun w => (D.R.sigW w.1).1) hr
    (fun _ p => mpTrivialAb D p (nonempty_coefficient_field p).some) (fun w p => Option (Pt w.1 p))
    (fun w p y => y.elim (nonempty_coefficient_field p).some (fld w.1 p))
    (fun w p y => y.elim (zeroLattice D) (L w.1 p))
    (fun w p y => match y with
      | none => zeroLattice_laws D _ _ (by have := hr w; omega)
      | some y => hL w.1 p y)
    (fun _ _ => none) (fun _ _ => zeroLattice_subsingleton D),
    fun j => if h : 1 ≤ j ∧ j < D.R.m then ⟨j, h⟩ else ⟨1, le_rfl, hm⟩, fun j h1 h2 => ?_⟩
  beta_reduce
  rw [dif_pos (And.intro h1 h2)]
  exact ⟨⟨rfl, rfl⟩, fun p y => ⟨some y, rfl, LinearEquiv.refl _ _, fun a b => rfl⟩⟩
