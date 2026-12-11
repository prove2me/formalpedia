-- Prove2me | solution 1 for GlobalTheory.AmbCrd.majAt_rdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T21:00:43.695473+00:00
-- url     : https://prove2.me/submissions/d85e4396-a3de-44d3-abf7-5b60ac6ee77b

import Mathlib
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_4a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrmOfPosDef
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefMapEmbeddingOfPositiveAtPlaceStatement
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FgSpanTopOfLatticeCompatibleSemilinearStatement
import Definitions.hex_c2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormAtStandardFrameEqNormComplexFormStatement
import Definitions.hex_88.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmbExOfRx
import Theorems.hex_02.hex_5f.Thm_GlobalTheory_AmbCrd_majAt_frm
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_ec.hex_ec.Thm_GlobalTheory_AmbCrd_rdx_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
  NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AmbCrd
open Formalism.L2.DIV Formalism.L2.Rows
variable (D : D7) {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ} (A : FamIn D.what₂.LL G Pl0 T m)
  (P : Subgroup G) (ψ : P →* D.what₂.LLˣ)
namespace GlobalTheory.AmbCrd
theorem _root_.solution {t1 t2 : T} (e : t1 = t2) (h : rDim D A P ψ t2 = rDim D A P ψ t1) (v : InfinitePlace D.what₂.LL)
    (hp : PosAt (rH D A P ψ t1) v) (x y : Fin (rDim D A P ψ t1) → D.what₂.LL) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun D.what₂.LL _) (frm (rH D A P ψ t2)) v (rdx h x) (rdx h y) =
      hAt (rH D A P ψ t1) v x y := by
  subst e
  have := D.tcLL
  rw [rdx_refl, rdx_refl]
  exact majAt_frm _ v hp x y
end GlobalTheory.AmbCrd
