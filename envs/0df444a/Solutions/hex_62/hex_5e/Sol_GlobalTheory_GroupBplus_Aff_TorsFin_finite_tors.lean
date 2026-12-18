-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.TorsFin.finite_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T01:22:21.16395+00:00
-- url     : https://prove2.me/submissions/1ce338e4-f6aa-4055-b638-5a90ea012a18

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTorsionPrechartCoverStatement
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFiniteSemiabelianOverAlgClosed
import Theorems.hex_6c.hex_fe.Thm_GlobalTheory_GroupBplus_Aff_TorsFin_finite_algHom_of_away
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ac.hex_70.Thm_GlobalTheory_HeckeTate_IsUnimod_bij
import Theorems.hex_df.hex_26.Thm_GlobalTheory_T_exists_finite_torsion_prechart_cover
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.TorsFin
namespace GlobalTheory.GroupBplus.Aff.TorsFin
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → Finite (Tors G N K) := by
  intro R K _ _ _ _ _ _ _ _ G _ _ hG N hN
  obtain ⟨Idx, _, q, c, hc⟩ := GlobalTheory.T.exists_finite_torsion_prechart_cover R K G hG N hN
  haveI : ∀ i, Finite ((c i).C →ₐ[R] K) := fun i =>
    finite_algHom_of_away R K (c i).r (fun h => (c i).hr (h ▸ (q i).asIdeal.zero_mem)) (c i).C
  refine Finite.of_surjective
    (fun x : Σ i, ((c i).C →ₐ[R] K) => torsMap x.2 (c x.1).j) ?_
  intro z
  obtain ⟨i, hi⟩ := hc K z
  obtain ⟨ψ, -, hψ⟩ := ((c i).bij K).surjOn hi
  exact ⟨⟨i, ψ⟩, hψ⟩
end GlobalTheory.GroupBplus.Aff.TorsFin
