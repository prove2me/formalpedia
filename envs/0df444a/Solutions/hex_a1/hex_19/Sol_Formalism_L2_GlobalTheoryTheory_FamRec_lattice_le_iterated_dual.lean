-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.lattice_le_iterated_dual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:06:12.764217+00:00
-- url     : https://prove2.me/submissions/21f6df4b-8a01-4b15-845e-b4a43d581dec

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_0f.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_mem_idealSmul_of_loc
import Theorems.hex_b6.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plB_plF
import Theorems.hex_c7.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plF_plB
import Theorems.hex_2e.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_apply
import Theorems.hex_fa.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
theorem solution (hτ : TauNat L) (hAtT : AtT L)
    (hg1 : ∀ u w, D.what₂.places.resChar w ≠ (D.mem u).A.T →
      DV.LocLe (D.plEq w) ⌊DV.ur D w (L.tau w)⌋₊ (L.NuLat u) (DV.MramL D u) ∧
      (L.lenMN u w : ℝ) ≤ (D.duS u : ℝ) * (L.tau w + L.io w))
    (htT : ∀ u w, D.what₂.places.resChar w = (D.mem u).A.T → L.tau w = 0) (u : D.what₂.Word) :
    L.NuLat u ≤ itD L u := by
  intro x hx
  refine mem_idealSmul_of_loc (tauZ L) (tauZ_nonneg L hτ) _ x (fun z => ?_)
  obtain ⟨w, rfl⟩ : ∃ w, z = plF D w := ⟨plB D z, (plF_plB D z).symm⟩
  by_cases hT : D.what₂.places.resChar w = (D.mem u).A.T
  · obtain ⟨s, hs, hsx⟩ := hAtT u w hT x hx
    have h0 : (tauZ L (plF D w)).toNat = 0 := by
      rw [tauZ_apply, plB_plF, htT u w hT]; simp [DV.ur]
    exact ⟨s, hs, by rw [h0]; exact hsx⟩
  · obtain ⟨s, hs, hsx⟩ := (hg1 u w hT).1 x hx
    have h0 : (tauZ L (plF D w)).toNat = ⌊DV.ur D w (L.tau w)⌋₊ := by
      rw [tauZ_apply, plB_plF]; exact Int.floor_toNat _
    exact ⟨s, hs, by rw [h0]; exact hsx⟩
