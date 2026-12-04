-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.local_unitary_of_matching
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:17:11.581389+00:00
-- url     : https://prove2.me/submissions/4e310681-d4a4-422c-ae21-e3c6bc962e06

import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalUnitaryOfMatchingZero
import Theorems.hex_ee.hex_06.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_stabiliser_of_class_local_eq
import Theorems.hex_ce.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_local_Q_eq_of_dual_P
import Theorems.hex_bc.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_local_dual_Q_eq_of_P
import Theorems.hex_95.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_stabiliser_of_dual_local_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a9.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_stabiliser_of_local_transport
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
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution {A : AtTTied u} (K : ClsTied u i hi) (L : LvTied u A i hi)
    (fMe : ∀ v, K.lev.fM (A.eV v).1 (A.eV v).2 ≃+ (D.mem u).A.Fv v) (hfv : FvTie L K fMe)
    (v : (D.mem u).A.vT) (c c2 : (D.mem u).C.cls i) (Γ : GL (Fin (D.R.N i)) D.host.E)
    (hΓ : Γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
    (hU : (K.y c).1⁻¹ * bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) Γ * (K.y c2).1 ∈
      UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (hP : Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (mulLat (Γ : Matrix _ _ D.host.E) (clsCrd D u i hi c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (clsCrd D u i hi c))
    (hPd : Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (mulLat (Γ : Matrix _ _ D.host.E) (Ld D u i hi c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (Ld D u i hi c))
    (hF : ∀ z (hz : z ∈ Ld D u i hi c2), ∃ a : 𝓞 D.host.F, a ∉ (A.eV v).1.asIdeal ∧
      ∃ h : (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a) • ((Γ : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) *ᵥ z) ∈
          Ld D u i hi c,
        (D.fm u).fv i v c (L.pr v c ⟨_, h⟩) =
          (D.fm u).fv i v c2 (L.pr v c2 ⟨(algebraMap (𝓞 D.host.F) (𝓞 D.host.E) a) • z,
            Submodule.smul_mem _ _ hz⟩)) :
    bc (prV (E := D.host.E) (A.eV v).1) ((K.y c).1⁻¹ * bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) Γ * (K.y c2).1) ∈ K.lev.Uloc (A.eV v).1 := by
  rw [K.lev.UlocAlt _ (A.eV v).2]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Formalism.UG.P.afsplit_bc_mem _ _ _ _ hU, ?_⟩, ?_⟩
  · exact stabiliser_of_class_local_eq A K v c c2 Γ hP (local_Q_eq_of_dual_P A v c c2 Γ hΓ hPd)
  · exact stabiliser_of_local_transport K L fMe hfv v c c2 Γ (stabiliser_of_dual_local_eq A K v c c2 Γ hPd (local_dual_Q_eq_of_P A v c c2 Γ hΓ hP)) hF
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
