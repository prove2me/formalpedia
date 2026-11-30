-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.isAffineOpen_iInf_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:05:14.85365+00:00
-- url     : https://prove2.me/submissions/11626033-19db-47f4-bf7f-cc9a04ec472c

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_6d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsAffineOpenPreimageEqOfIsNilpotent
import Definitions.hex_d8.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningVeryAmpleOpensExist
import Theorems.hex_4c.hex_ff.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_basicOpen_eq_inf_nonzeroLocus
import Theorems.hex_8b.hex_c3.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_basicOpen_eq_inf_iInf
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution {X : Scheme.{0}} {R : Type} [CommRing R]
    {f : X ⟶ Spec (CommRingCat.of R)} {H : LB X} {m : ℕ} {s : Fin (m + 1) → LB.Sec H}
    (h : VeryAmpleBy f H s) {S : Finset (Fin (m + 1))} (hS : S.Nonempty) :
    IsAffineOpen (⨅ i ∈ S, nonzeroLocus (s i)) := by
  obtain ⟨i, hi⟩ := hS
  obtain ⟨hA, r, hr, -⟩ := h.2 i
  obtain ⟨g, hg⟩ := exists_basicOpen_eq_inf_iInf s i
    (fun j => ⟨r j, basicOpen_eq_inf_nonzeroLocus (s i) (s j) (r j) (hr j)⟩) S
  have e : ⨅ j ∈ S, nonzeroLocus (s j) = X.basicOpen g := by
    rw [hg]
    exact (inf_eq_right.2 (iInf₂_le i hi)).symm
  rw [e]
  exact hA.basicOpen g
end GlobalTheory.CompanionTheory.FormalAlg.Lift
