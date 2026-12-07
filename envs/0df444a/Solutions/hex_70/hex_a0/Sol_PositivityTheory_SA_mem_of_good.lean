-- Prove2me | solution 1 for PositivityTheory.SA.mem_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:46:34.640195+00:00
-- url     : https://prove2.me/submissions/ab075849-aac8-4696-a3c7-a951404d872b

import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstOfGood
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Definitions.hex_b7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflectionsStatement
import Definitions.hex_8d.hex_ea.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_EqTopOfLines
import Theorems.hex_0b.hex_10.Thm_PositivityTheory_SA_exists_line
import Theorems.hex_1c.hex_2d.Thm_PositivityTheory_SA_eq_top_of_lines
import Theorems.hex_fb.hex_bd.Thm_GlobalTheory_ThK_Dbl_normOne_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SA
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
namespace PositivityTheory.SA
theorem _root_.solution (hH : GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne) (hc : IsCMExt F E σ) [IsGalois ℚ E] {X : Spc F E n}
    (hJ : IsHermND σ X.Jᵀ) (T : Finset (Pl F)) (L : Subgroup (UA σ X.J)) (hL : IsClosed (L : Set (UA σ X.J)))
    (hr : ratU σ X.J ≤ L) (hv : ∀ v ∉ T, SplitsFully E v → ∀ u ∈ UAt σ X (evFin F v), u ∈ L) (g : UA σ X.J) : g ∈ L := by
  refine eq_top_of_lines hc hJ (fun R h1 h2 z => ?_) hL g
  obtain ⟨S, cS, s1, s2⟩ := exists_line (F := F) h1 h2
  refine ⟨S z, normOne_mem hH hc T (L.comap S) (hL.preimage cS) (fun z h => hr (s2 z h))
    (fun v a b z hz => hv v a b _ fun t ht => ?_) z, s1 z⟩
  rw [s1, add_sub_cancel_left, ← smul_assoc, hz t ht, zero_smul]
end PositivityTheory.SA
