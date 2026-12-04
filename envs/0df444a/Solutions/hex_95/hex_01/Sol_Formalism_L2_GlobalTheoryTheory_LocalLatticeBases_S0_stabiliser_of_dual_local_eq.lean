-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.stabiliser_of_dual_local_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:52:46.557037+00:00
-- url     : https://prove2.me/submissions/f46e5791-de10-47be-9aad-4259bde90339

import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalUnitaryOfMatchingZero
import Theorems.hex_8e.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_Comp_mem_hat_glob
import Theorems.hex_d4.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_dual_base_lattice_full
import Theorems.hex_15.hex_b5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_dual_class_lattice_eq_global
import Theorems.hex_0f.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_locV
import Theorems.hex_86.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_norm
import Theorems.hex_e5.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_stab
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
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (A : AtTTied u) (K : ClsTied u i hi) (v : (D.mem u).A.vT) (c c2 : (D.mem u).C.cls i)
    (g : GL (Fin (D.R.N i)) D.host.E)
    (hP : Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (mulLat (g : Matrix _ _ D.host.E) (Ld D u i hi c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (Ld D u i hi c))
    (hQ : Formalism.HermitianLatticesTheory.localization₂ (rlvQ A v) (mulLat (g : Matrix _ _ D.host.E) (Ld D u i hi c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (rlvQ A v) (Ld D u i hi c)) :
    bc (prV (E := D.host.E) (A.eV v).1) ((K.y c).1⁻¹ *
      bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) g * (K.y c2).1) ∈
      stabGL (latS (F := D.host.F) ((A.eV v).1.adicCompletion D.host.F)
        (intV D.host.E (A.eV v).1)
        (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) K.lev.Lb)) := by
  have hN := rlv_norm A v
  have hy : ∀ c1 (x : Fin (D.R.N i) → D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F),
      x ∈ Formalism.L2.GlobalTheoryTheory.Comp.hat D.host.F (Ld D u i hi c1) ↔
        (((K.y c1).1⁻¹ : GL (Fin (D.R.N i)) _) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) _) *ᵥ x ∈
          Formalism.L2.GlobalTheoryTheory.Comp.hat D.host.F (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) K.lev.Lb) := by
    intro c1 x
    rw [dual_class_lattice_eq_global K c1]
    exact Formalism.L2.GlobalTheoryTheory.Comp.mem_hat_glob (dual_base_lattice_full K) _ x
  exact rlv_stab (A.eV v).1 (K.y c).1 (K.y c2).1 (hy c) (hy c2) g
    (rlv_locV (A.eV v).1 (A.Pv v) (rlvQ A v) hN hP.le hQ.le)
    (rlv_locV (A.eV v).1 (A.Pv v) (rlvQ A v) hN hP.ge hQ.ge)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
