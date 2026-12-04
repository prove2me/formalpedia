-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.backward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:06:56.34261+00:00
-- url     : https://prove2.me/submissions/0839e420-d1b2-45fe-9cee-d475b4084f94

import Definitions.hex_34.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CoeffOfSpan
import Definitions.hex_6d.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsAdmissibleIntegralBasisChangeOne
import Theorems.hex_e3.hex_80.Thm_Formalism_L2_SG_Pf_Cnt_R3_UU_eq
import Theorems.hex_21.hex_fe.Thm_Formalism_L2_SG_Pf_Cnt_R3_blat_eq
import Theorems.hex_a4.hex_b0.Thm_Formalism_L2_SG_Pf_Cnt_R3_mplus1_loc
import Theorems.hex_b5.hex_73.Thm_Formalism_L2_SG_Pf_Cnt_R3_isAdmissibleIntegralBasisChange_one
import Theorems.hex_52.hex_a5.Thm_Formalism_L2_SG_Pf_Cnt_R3_BB_le_Lam
import Theorems.hex_58.hex_6a.Thm_Formalism_L2_SG_Pf_Cnt_R3_MMg_le_BB
import Theorems.hex_da.hex_08.Thm_Formalism_L2_SG_Pf_Cnt_R3_indep
import Theorems.hex_0b.hex_9b.Thm_Formalism_L2_SG_Pf_Cnt_R3_loc_BB_ng
import Theorems.hex_3e.hex_46.Thm_Formalism_L2_SG_Pf_Cnt_R3_prim0
import Theorems.hex_a8.hex_91.Thm_Formalism_L2_SG_Pf_Cnt_R3_prim1
import Theorems.hex_a6.hex_d1.Thm_Formalism_L2_SG_Pf_Cnt_R3_xlam0
import Theorems.hex_c3.hex_ec.Thm_Formalism_L2_SG_Pf_Cnt_R3_xlam1
import Theorems.hex_13.hex_ec.Thm_Formalism_L2_SG_Pf_Cnt_R3_xs_locGen
import Theorems.hex_f0.hex_1d.Thm_Formalism_L2_SG_Pf_Cnt_R3_z_mem_MMg
import Theorems.hex_83.hex_43.Thm_Formalism_L2_SG_Pf_UU_eq
import Theorems.hex_29.hex_14.Thm_Formalism_MainNotions_BridgeRowsGenus_unimodular_mem_genus
import Theorems.hex_3c.hex_46.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_z__mem_MMg_3057dd389ce8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T T' : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {F' : LFlag (VS D) D.R.rS T'}
  {Λ : Submodule (𝓞 D.host.E) (VS D).V}
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution (hU : Formalism.MainNotions.BridgeRowsGenus.LocUnimod) {Z : MatZ D} (hz : F'.zt = F'.fl.z)
    (hZ : ZhatL (lf D F0) F' = Z) (hG : GZ T T' (Zhat F0 F'.fl) ≠ 0)
    (hlat : Submodule.IsLattice D.host.E Λ) (huni : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ)
    (hB : Λ ⊓ (UPair D F0 F').restrictScalars (𝓞 D.host.E) = BB D F0 F') :
    IsRowLat D F0 Λ ∧ F' ∈ EZ T' F0 Λ Z := by
  have hw := indep D F0 F'.fl hG
  have hX0 := xlam0 hw hB
  have hX1 := xlam1 hw hB
  have hzΛ : F0.z ∈ Λ := BB_le_Lam hw hB (MMg_le_BB D F0 F' (z_mem_MMg D F0 F'))
  have hz'Λ : F'.fl.z ∈ Λ := BB_le_Lam hw hB (MMg_le_BB D F0 F' (z'_mem_MMg D F0 F'))
  have hFC0 : IsFixedConv Λ (gS D) (lf D F0) := by
    refine ⟨fun P => ?_, prim0 hw hB⟩
    obtain ⟨c, hc0, hc1, hc2⟩ := xs_locGen D F0 P
    exact ⟨c, hc0, hc1, by rw [hX0]; exact hc2⟩
  have hFC1 : IsFixedConv Λ (gS D) F' := by
    refine ⟨fun P => ?_, prim1 hw hB⟩
    obtain ⟨c, hc0, hc1, hc2⟩ := xs_locGen D F'.fl P
    exact ⟨c, hc0, hc1, by rw [hX1]; exact hc2⟩
  have h1 := isAdmissibleIntegralBasisChange_one hB
  refine ⟨⟨Formalism.MainNotions.BridgeRowsGenus.unimodular_mem_genus hU D.sp.cm (VS D) Λ hlat huni,
    ⟨hlat, huni, ⟨hzΛ, rfl⟩, hFC0⟩, hX0⟩, ⟨⟨hz'Λ, hz⟩, ⟨1, h1⟩, hG⟩, h1, ⟨1, h1, fun P => ?_⟩,
    ⟨hFC1, hX1⟩, hZ⟩
  have := P.isPrime
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · rw [blat_eq hX0 hX1 hz, hB, mplus1_loc hX0 P.asIdeal hg]
  · rw [blat_eq hX0 hX1 hz, hB, UU_eq hX0 hX1 hz, loc_BB_ng D F0 F' P.asIdeal hg]
end Formalism.L2.SG.Pf.Cnt.R3
