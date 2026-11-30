-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_htenW_int_a637bc70d967
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:00:16.690281+00:00
-- url     : https://prove2.me/submissions/646543ae-4280-47eb-b185-4e8dab72bce3

import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
import Definitions.hex_ac.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevA
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ae.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsLat
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Theorems.hex_c1.hex_93.Thm_P2M_Formalism_BasicNotions_Examples__NZ_intP_smul_51b839ac937c
import Theorems.hex_bd.hex_87.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Dl0_int_c34d3ed77463
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v : Fin P.nV) (y : MvPolynomial (Fin (P.n' v) × (Fin (P.m + 1) × Fin (P.m + 1))) Kf)
    (hy : y ∈ HtenW O (P.lam0 v) fun s => extO O (P.ι v) (P.σ v) s.val (L0 P v)) : P.vEmb v y ∈ intP P := by
  unfold HtenW tensorLat at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨G, hG, rfl⟩ := hy
    rw [map_prod]
    refine Subring.prod_mem _ fun s _ => ?_
    obtain ⟨g, hg⟩ := Dl0_int P v s (G s) (hG s)
    refine ⟨rename (fun y => (⟨v, (s, y)⟩ : Σ v : Fin P.nV, Fin (P.n' v) × _)) g, ?_⟩
    rw [map_rename, hg]
    unfold Places.vEmb blockEmb
    rw [rename_rename]; rfl
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Subring.add_mem _ ha hb
  | smul o a _ ha =>
    rw [← algebraMap_smul Kf o a, map_smul, algebraMap_smul]
    exact intP_smul P o ha
end Formalism.BasicNotions.Examples₂.NZ
