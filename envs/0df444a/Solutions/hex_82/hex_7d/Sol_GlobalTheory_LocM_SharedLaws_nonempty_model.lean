-- Prove2me | solution 1 for GlobalTheory.LocM.SharedLaws.nonempty_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:45:43.269254+00:00
-- url     : https://prove2.me/submissions/00a9e9d0-8bb6-4860-b0e0-03fad1b5cfd5

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_b3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExistsStatement
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyOfModToModIso
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompNonemptyFiniteGenFrTrdeg
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_Exist_comp_nonempty_finite_genFr_trdeg
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_ac.hex_70.Thm_GlobalTheory_HeckeTate_IsUnimod_bij
import Theorems.hex_7f.hex_2e.Thm_GlobalTheory_ShFam_Descent_exists_tie_frame
import Theorems.hex_2b.hex_cf.Thm_GlobalTheory_ShFam_Descent_ptF_snd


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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open TopologicalSpace
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.SharedLaws
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.LocM.SharedLaws
theorem _root_.solution (h1 : 1 ≤ Dw.p + Dw.q) (Z : Mdl Y i₀) : Nonempty Z.X := by
  obtain ⟨⟨C⟩, -, h, -⟩ := GlobalTheory.Exist.comp_nonempty_finite_genFr_trdeg E H Dw Z.i.l (Xo Z.i.l) Z.i.c h1
  obtain ⟨P, -⟩ := h C
  obtain ⟨g, -⟩ := Descent.exists_tie_frame (Z := Y Z.i) P rfl
  obtain ⟨w, -⟩ := Z.bij _ _ _ (Descent.ptF_snd P) g.v ⟨fun τ i => ⟨g.tan τ i, g.eig τ i⟩, g.basis⟩
  exact ⟨w (IsLocalRing.closedPoint _)⟩
end GlobalTheory.LocM.SharedLaws
