-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Model.exists_levOf_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:19.665863+00:00
-- url     : https://prove2.me/submissions/16bf409d-d9e1-4e66-b4f5-3bea03cc33e7

import Mathlib
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_d0.hex_61.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemLevelOfLocalDepth
import Theorems.hex_43.hex_26.Thm_Formalism_IndefR_Seed_FrmP_isSDFrame_std
import Theorems.hex_8e.hex_e9.Thm_GlobalTheory_Mem_HostFrames_stdLat_diag
import Theorems.hex_46.hex_77.Thm_GlobalTheory_Mem_R3_Model_mem_vGs_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px)
theorem solution (h : I.Ok) (U : Set I.ι) (L : Formalism.IndefR.Links.LevCh X.toD7 (TupU I U))
    (hC : L.C = Top.Fr.at X I.C) (hx : L.xiH = fun t => I.xi (ixOf I U t)) (hQ : L.Q = fun t => I.Q (ixOf I U t))
    (hL : L.Is (mu0F (X := X.B.fields) (tuOf I U))) : ∃ L', LevOf X I U L' := by
  have hd : DiagSpaces X.toD7.sp := h.spaces
  obtain ⟨hst, hstX⟩ := GlobalTheory.Mem.HostFrames.stdLat_diag hd
  refine ⟨{ L with βX := 1, βV := fun _ => 1, ΛX := Formalism.IndefR.Seed.FrmP.coordL _, ΛV := fun _ => Formalism.IndefR.Seed.FrmP.coordL _ },
    ⟨⟨hL.mu0, hL.eta, hL.xi, hL.xi_inj, hL.xi_base, hL.xi_fin, hL.xi_triv, hL.xi_tame, hL.Pg, hL.Q_pl, hL.Q_off, hL.Q_de,
      hL.Q_ram, hL.chi, hL.xiR, hL.βY, Formalism.IndefR.Seed.FrmP.isSDFrame_std _ hstX 1,
      fun i => Formalism.IndefR.Seed.FrmP.isSDFrame_std _ (hst _).2.1 1, hL.βW⟩, hC, fun t => congrFun hx t, ?_,
      fun t => congrFun hQ t, fun _ => rfl, rfl⟩⟩
  refine Finset.ext fun P => (hL.Pg P).trans ?_
  rw [hC]
  exact (mem_vGs_iff I h P).symm
