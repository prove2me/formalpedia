-- Prove2me | solution 1 for GlobalTheory.ZH.InFibChart.inFib_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:06:30.153622+00:00
-- url     : https://prove2.me/submissions/c5b0f6ef-52bb-48ec-9780-d78c96d55f1a

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomGenericPoint
import Theorems.hex_02.hex_7f.Thm_GlobalTheory_ZH_InFibChart_eval_scale
import Theorems.hex_f0.hex_db.Thm_GlobalTheory_ZH_InFibChart_exists_subst
import Theorems.hex_e4.hex_67.Thm_GlobalTheory_ZH_InFibChart_exists_change
import Theorems.hex_73.hex_49.Thm_GlobalTheory_ZH_InFibChart_crd_change
import Theorems.hex_a7.hex_ed.Thm_GlobalTheory_ZH_InFibChart_tors_change

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.InFibChart
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J} (Q : Clos ρ M U₀ EE)
namespace GlobalTheory.ZH.InFibChart
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), BaseFacts S M U₀ EE → ∀ (Q : Clos ρ M U₀ EE) (K : Type) [Field K] (l : Q.Λ) (x' : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme) (w : S.J → K), Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) x' w → (∀ (d : ℕ) (Pf : MvPolynomial S.J K), d ≤ S.N ^ S.g * S.g.factorial → Pf.IsHomogeneous d → (∀ v ∈ Q.Tors (x' ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom) l, MvPolynomial.eval v Pf = 0) → MvPolynomial.eval w Pf = 0) → Q.InFib (x' ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι) := by
  intro o Ω _ _ _ _ S ρ M U₀ EE hB Q K _ l x w hw H l' x' w' hx hw' d Pf hd hPf hT
  rw [Category.assoc] at hT
  obtain ⟨t, ht⟩ : ∃ t, x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom = t := ⟨_, rfl⟩
  have ht' : x' ≫ (Q.P.hom ⁻¹ᵁ Q.W l').ι ≫ Q.P.hom = t := by rw [← Category.assoc, hx, Category.assoc, ht]
  rw [ht] at hT H
  have hl : t (IsLocalRing.closedPoint K) ∈ Q.W l := by
    rw [← ht]
    exact (x (IsLocalRing.closedPoint K)).2
  have hl' : t (IsLocalRing.closedPoint K) ∈ Q.W l' := by
    rw [← ht']
    exact (x' (IsLocalRing.closedPoint K)).2
  obtain ⟨g, hg, hc⟩ := exists_change Q l l' hl hl'
  obtain ⟨u, rfl⟩ := crd_change Q hB.ov.ne l l' x x' t hx ht rfl hl hl' g hc hw hw'
  obtain ⟨F, hF, hev⟩ := exists_subst (g.map fun a => M.val t a) hPf
  have h0 := H d F hd hF fun v hv => by
    rw [hev]
    exact hT _ (tors_change Q hB l l' t rfl hl g hg hv)
  rw [eval_scale u _ hPf, ← hev, h0, mul_zero]
end GlobalTheory.ZH.InFibChart
