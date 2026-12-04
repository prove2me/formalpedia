-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.local_dual_Q_eq_of_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:00:13.006967+00:00
-- url     : https://prove2.me/submissions/47929b16-f5b2-4922-bb54-8d87b763faf3

import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalUnitaryOfMatchingZero
import Theorems.hex_25.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_coordFacts
import Theorems.hex_44.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_dualQ
import Theorems.hex_19.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_locP_mulLat_le
import Theorems.hex_bb.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_mulLat_inv
import Theorems.hex_8a.hex_8c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_sig_sig
import Theorems.hex_42.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_tld_isLat
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms Matrix Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m}
set_option maxHeartbeats 2000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (A : AtTTied u) (v : (D.mem u).A.vT) (c c2 : (D.mem u).C.cls i)
    (g : GL (Fin (D.R.N i)) D.host.E) (hgU : g ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
    (hP : Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (mulLat (g : Matrix _ _ D.host.E) (clsCrd D u i hi c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (clsCrd D u i hi c)) :
    Formalism.HermitianLatticesTheory.localization₂ (rlvQ A v) (mulLat (g : Matrix _ _ D.host.E) (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c2))) =
      Formalism.HermitianLatticesTheory.localization₂ (rlvQ A v) (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c)) := by
  obtain ⟨hdd, -, hH⟩ := rlv_coordFacts (D := D) (u := u) i hi
  have hfgL : ∀ c1, (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c1))).FG := fun c1 => by
    rw [hdd c1]; exact Module.Finite.iff_fg.1 (tld_isLat (D := D) (u := u) i hi c1).1
  have hBB : ∀ c1, Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi)
      (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c1))) ≤ Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c1) := fun c1 => by
    rw [hdd c1]
  have hgU' : g⁻¹ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) := inv_mem hgU
  have hg1 : cT (sigD D : D.host.E →+* D.host.E) (g : Matrix _ _ D.host.E) * gramN D i hi * (g : Matrix _ _ D.host.E) =
      gramN D i hi := hgU
  have hg1' : cT (sigD D : D.host.E →+* D.host.E) ((g⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix _ _ D.host.E) * gramN D i hi *
      ((g⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix _ _ D.host.E) = gramN D i hi := hgU'
  apply le_antisymm
  · apply rlv_dualQ (sigD D) rlv_sig_sig (gramN D i hi) hH _ hg1 (A.Pv v) (hfgL c) (hBB c)
    rw [hdd c, hdd c2]
    exact hP.ge
  · have h1 : Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c2))) ≤
        Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (mulLat ((g⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix _ _ D.host.E)
          (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c)))) := by
      rw [hdd c, hdd c2]
      have := rlv_locP_mulLat_le (A.Pv v) ((g⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix _ _ D.host.E) hP.le
      rwa [rlv_mulLat_inv] at this
    have h2 := rlv_dualQ (sigD D) rlv_sig_sig (gramN D i hi) hH _ hg1' (A.Pv v) (hfgL c2) (hBB c2) h1
    have h3 := rlv_locP_mulLat_le (rlvQ A v) (g : Matrix _ _ D.host.E) h2
    have e3 := rlv_mulLat_inv g⁻¹ (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) (clsCrd D u i hi c))
    rw [inv_inv] at e3
    rw [e3] at h3
    exact h3
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
