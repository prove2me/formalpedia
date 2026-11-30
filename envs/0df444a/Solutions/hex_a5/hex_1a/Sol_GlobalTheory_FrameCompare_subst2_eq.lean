-- Prove2me | solution 1 for GlobalTheory.FrameCompare.subst2_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:17:35.915157+00:00
-- url     : https://prove2.me/submissions/774914f3-5431-4617-a3a4-b6f86d904c78

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_2e.hex_31.Thm_GlobalTheory_FrameCompare_jetSubstP_congr
import Theorems.hex_e7.hex_b4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_jetSubstP_congr
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {S : Type} [CommRing S] {d : ℕ}
attribute [local semireducible] castGen

namespace GlobalTheory.FrameCompare
theorem _root_.solution {n : ℕ} (m : ℕ) (a b : Pt S n d) (φ ψ : Fin d → MvPolynomial (Fin n × Fin d) S)
    (ha : ∀ i, (Ideal.Quotient.mk _ (φ i) : Jet S (Fin n × Fin d) m) = psJet m (a i))
    (hb : ∀ i, (Ideal.Quotient.mk _ (ψ i) : Jet S (Fin n × Fin d) m) = psJet m (b i)) :
    subst2 m a b = jetSubstP m fun p : Fin 2 × Fin d => (![φ, ψ] : Fin 2 → _) p.1 p.2 :=
  jetSubstP_congr m (φ := fun p : Fin 2 × Fin d => psTrunc m ((![a, b] : Fin 2 → Pt S n d) p.1 p.2)) (by
    rintro ⟨l, i⟩
    fin_cases l
    exacts [(ha i).symm, (hb i).symm])
end GlobalTheory.FrameCompare
