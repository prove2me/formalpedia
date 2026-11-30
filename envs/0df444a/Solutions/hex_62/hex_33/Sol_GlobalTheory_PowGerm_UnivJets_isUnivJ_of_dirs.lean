-- Prove2me | solution 1 for GlobalTheory.PowGerm.UnivJets.isUnivJ_of_dirs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:59:56.689581+00:00
-- url     : https://prove2.me/submissions/a8f36de0-92c5-4d33-92de-ee7bac49bcb6

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveOfKerLeMapSupSq
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Theorems.hex_03.hex_03.Thm_GlobalTheory_PowGerm_UnivJets_univ_of_dirs
import Theorems.hex_27.hex_c5.Thm_GlobalTheory_PowGerm_UnivJets_idAt_homAt
import Theorems.hex_28.hex_a3.Thm_GlobalTheory_PowGerm_UnivJets_idAt_inj
import Theorems.hex_d2.hex_e9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_comp_one__39cc6a6ed057


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PowGerm.UnivJets
variable {V : Type} [CommRing V] {G : Over (Sp V)}
namespace GlobalTheory.PowGerm.UnivJets
theorem _root_.solution [GrpObj G] {d : ℕ}
    {x : ∀ m, Chart.sp (R₀ := V) (Chart.JetR V (Fin d) m) ⟶ G} (hx : Chart.IsUnivChart G d x)
    (z : JetPts G (Fin 1 × Fin d))
    (htr : ∀ m, Formalism.L2.Pj.homAt (𝟙 (Sp V))
      (jetTrunc : Jet V (Fin 1 × Fin d) (m + 1) →ₐ[V] Jet V (Fin 1 × Fin d) m) ≫ z (m + 1) = z m)
    (haug : ∀ m, Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetAug : Jet V (Fin 1 × Fin d) m →ₐ[V] V) ≫ z m = 1)
    (hdir : ∀ j, idAt _ ≫ Formalism.L2.Pj.homAt (𝟙 (Sp V))
      (jetTan ((0 : Fin 1), j) : Jet V (Fin 1 × Fin d) (0 + 1) →ₐ[V] DualNumber V) ≫ z 1 =
        Chart.spMap (Chart.dualLift (Pi.single j 1)) ≫ x 1) :
    IsUnivJ G (Fin 1 × Fin d) z := by
  refine ⟨htr, haug, fun A _ _ aug m hA y hy => ?_⟩
  obtain ⟨ψ, ⟨h1, h2⟩, hu⟩ := univ_of_dirs (oneCol d) hx (fun m => idAt (Jet V (Fin 1 × Fin d) m) ≫ z m)
    (fun m => (idAt_homAt (jetTrunc : Jet V (Fin 1 × Fin d) (m + 1) →ₐ[V] Jet V (Fin 1 × Fin d) m)
      (z (m + 1))).symm.trans (congrArg (idAt _ ≫ ·) (htr m)))
    (fun m => (idAt_homAt (jetAug : Jet V (Fin 1 × Fin d) m →ₐ[V] V) (z m)).symm.trans
      (by rw [haug, Chart.comp_one']))
    (fun j => (jetTan ((0 : Fin 1), j) : Jet V (Fin 1 × Fin d) (0 + 1) →ₐ[V] DualNumber V))
    (fun j k => by
      show (MvPolynomial.aeval fun i => if i = ((0 : Fin 1), j) then (DualNumber.eps : DualNumber V) else 0)
        (MvPolynomial.X ((0 : Fin 1), k) : MvPolynomial (Fin 1 × Fin d) V) = _
      rw [MvPolynomial.aeval_X]
      simp only [Prod.mk.injEq, true_and])
    (fun j => (idAt_homAt (jetTan ((0 : Fin 1), j) : Jet V (Fin 1 × Fin d) (0 + 1) →ₐ[V] DualNumber V)
      (z 1)).symm.trans (hdir j))
    A aug m hA (idAt A ≫ y) (by rw [← idAt_homAt, hy, Chart.comp_one'])
  refine ⟨ψ, ⟨h1, idAt_inj (h2.trans (idAt_homAt (A := Jet V (Fin 1 × Fin d) m) ψ (z m)).symm)⟩, ?_⟩
  rintro ψ' ⟨h3, h4⟩
  exact hu ψ' ⟨h3, (congrArg (idAt A ≫ ·) h4).trans (idAt_homAt ψ' (z m))⟩
end GlobalTheory.PowGerm.UnivJets
