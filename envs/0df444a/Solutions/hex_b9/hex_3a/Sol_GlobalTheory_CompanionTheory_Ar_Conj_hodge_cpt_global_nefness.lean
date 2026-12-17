-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.hodge_cpt_global_nefness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:09:49.090613+00:00
-- url     : https://prove2.me/submissions/01d73945-823a-4ade-b9c5-13bf742432b2

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_b0.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalModelPowerFreeStatement
import Definitions.hex_2b.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesUnramifiedPrimesStatement
import Definitions.hex_49.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_M2ModelEstablishedStatement
import Definitions.hex_7d.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptGlobalNefBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c5.hex_5f.Thm_GlobalTheory_T_global_model_power_free
import Theorems.hex_3f.hex_b2.Thm_GlobalTheory_T_rootLineDeRhamModel_holds
import Theorems.hex_5e.hex_36.Thm_GlobalTheory_T_root_lines_unramified_primes
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
namespace GlobalTheory.CompanionTheory.Ar.Conj
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (Yl : ∀ (p : ℕ) (W : ValuationSubring ℂ), p.Prime → (p : ℂ) ∈ W.nonunits → LocalSystem Xo p W), (∀ p W hp hW i, (Yl p W hp hW i).SplitFibres ∧ (Yl p W hp hW i).N3) → ∀ (l : Level H) (c : Coeff l) (hg : ∀ p : ℕ, p.Prime → l.GoodAt p) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)), (∀ (p : ℕ) (W : ValuationSubring ℂ) (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (b : 𝓞 c.F →+* c.V W), (∀ x, ((b x : c.V W) : c.F) = (x : c.F)) → ReciprocityTheory.ChartRestriction.G.Geo.Tor.Dominates Y (Yl p W hp hW ⟨l, c, hg p hp⟩) b) → 1 ≤ D.p → 1 ≤ D.q → ∀ (S : Finset ℕ) [Fintype (CMType H)] (M : GlobalTheory.CompanionTheory.Ar.Top.RootModel (CMType H) (D.p + D.q)) (𝔐 : HodgeCpt Y S M.y) (Fl : 𝔐.Flag) (e : CMType H × Fin (D.p + D.q) → M.Ω), Fl.RootLines M.xdeg e → ∀ p : ℕ, p.Prime → 2 < p → p ∉ S → ¬ (p : ℤ) ∣ NumberField.discr E → ∀ mu : GlobalTheory.CompanionTheory.Ar.Top.Wt (CMType H) (D.p + D.q), GlobalTheory.CompanionTheory.Ar.Top.Dominant mu → GlobalTheory.CompanionTheory.Ar.Top.NefThreshold D.p p mu → M.NefAt p mu 0 := by
  intro E _ _ _ H D Xo Yl hYl l c hg Y hdom hp1 hq1 S _ M 𝔐 Fl e hRL p hp hp2 hpS hdisc mu hmu hthr
  have hfib := (GlobalTheory.T.global_model_power_free E H D Xo Yl hYl l c hg Y hdom).2 p hp
  obtain ⟨t⟩ := GlobalTheory.T.root_lines_unramified_primes E H D l (Xo l) c Y S M 𝔐 Fl e hRL p hp hpS hdisc hfib
  exact GlobalTheory.T.rootLineDeRhamModel_holds (CMType H) (D.p + D.q) M D.p p E H t hp hp2 hp1 (by omega) mu hmu hthr
end GlobalTheory.CompanionTheory.Ar.Conj
