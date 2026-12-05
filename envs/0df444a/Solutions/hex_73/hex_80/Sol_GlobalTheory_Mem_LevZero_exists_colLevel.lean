-- Prove2me | solution 1 for GlobalTheory.Mem.LevZero.exists_colLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:50:11.07606+00:00
-- url     : https://prove2.me/submissions/b82e259a-37df-4dc7-bc33-2f1fa3a1d078

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_1d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLevelOfStepZeroFormsLevelTrueColumns
import Theorems.hex_06.hex_2e.Thm_GlobalTheory_Mem_LevZero_exists_reindex
import Theorems.hex_07.hex_30.Thm_GlobalTheory_Mem_LevZero_not_both_mem
import Theorems.hex_7a.hex_98.Thm_GlobalTheory_Mem_LevZero_exists_place
import Theorems.hex_06.hex_7f.Thm_GlobalTheory_Mem_LevZero_mem_Uloc_iff_iwU
import Theorems.hex_28.hex_5e.Thm_GlobalTheory_Mem_LevZero_stab_class_lattice
import Theorems.hex_f9.hex_6b.Thm_GlobalTheory_Mem_LevZero_clsCrd_zero
import Theorems.hex_ed.hex_bc.Thm_GlobalTheory_Mem_LevZero_crdLat0_fin
import Theorems.hex_02.hex_3f.Thm_GlobalTheory_Mem_LevZero_crdLat0_span
import Theorems.hex_74.hex_ba.Thm_Formalism_BasicNotions_D7_T_ne_g
import Theorems.hex_f0.hex_5e.Thm_Formalism_L2_G_Triv_exists_place
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevZero
open scoped TensorProduct
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.LevZero
theorem _root_.solution (D : D7) (u : D.what₂.Word) {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
    (F : FormsTiedSym D u Ch chOf) :
    ∃ L : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u),
      SameCar (rank_eq_first_level D.R) L.Lb (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).lev.Lb
        L.Uloc (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).lev.Uloc
        L.U (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).lev.U
        (fun c => (L.y c).1) (fun c => ((F.cls 0 (Nat.zero_le _) (Or.inl rfl)).y c).1)
        (fun c s => (L.stabI c s).1) (fun c s => ((F.cls 0 (Nat.zero_le _) (Or.inl rfl)).stabI c s).1) ∧
      F.gl.sp = L.splitG ∧ ∀ i v h, F.glev0.fr i v h = reGL (rank_eq_first_level D.R) _ (L.frG i v h) := by
  obtain ⟨S, L, y, st, hbij, hlat, hinj, hrange, hcar, hfr⟩ :=
    exists_reindex (rank_eq_first_level D.R) (σ := sigD D) D.sp.gram0 (J' := gramN D 0 (Nat.zero_le _)) (fun _ _ => rfl)
      (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).lev F.glev0 (fun c => D.sp.crdLat0 (D.clsLat u 0 c))
      (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).y (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).y_bij
      (fun c x => by rw [← clsCrd_zero]; exact (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).y_lat c x)
      (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).stabI (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).stabI_inj
      (F.cls 0 (Nat.zero_le _) (Or.inl rfl)).stabI_range
  obtain ⟨w, hw⟩ := exists_place (F := D.host.F) (D.host.g 0) (D.host.g_prime 0)
  refine ⟨{
    Lb := S.Lb
    Lb_fin := S.Lb_fin
    Lb_span := S.Lb_span
    Lb_int := S.Lb_int
    Lb_dual := S.Lb_dual
    Lb_index := S.Lb_index
    Uloc := S.Uloc
    Uloc_le := S.Uloc_le
    Uloc_lev := S.Uloc_lev
    Uloc_hyp := fun v h0 h1 hT => S.Uloc_hyp v (fun h => Or.elim h h0 h1) hT
    splitG := F.gl.sp
    splitG_sig := F.gl.sp_sig
    frG := L.fr
    Uloc_g := fun i v h x hx => mem_Uloc_iff_iwU S L le_rfl (rank_eq_first_level D.R).le i v h
      (fun hT => not_both_mem ((Nat.coprime_primes (D.mem u).A.T_prime (D.host.g_prime i)).2 (D.T_ne_g u i)) v hT h) x hx
    fM := S.fM
    fM_acg := S.fM_acg
    fM_mod := S.fM_mod
    fT := S.fT
    fT_ne := S.fT_ne
    fT_T := S.fT_T
    fM_card := S.fM_card
    fT_L := S.fT_L
    UlocAlt := S.UlocAlt
    U := S.U
    U_eq := S.U_eq
    U_compact := S.U_compact
    U_open := S.U_open
    w1 := w
    reflection_mem_Glev_castSucc := hw
    y := y
    y_bij := hbij
    y_lat := hlat
    stabI := st
    stabI_inj := hinj
    stabI_range := fun c γ hγ => hrange c ⟨γ, hγ⟩
    stabI_lat := fun c γ x => stab_class_lattice S _ (crdLat0_fin D u c) (crdLat0_span D u c) (y c).1 (hlat c)
      (st c γ).1 ((hrange c (st c γ)).1 ⟨γ, rfl⟩) x }, hcar, rfl, hfr⟩
end GlobalTheory.Mem.LevZero
