-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.TypeLev.main_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:55.067022+00:00
-- url     : https://prove2.me/submissions/d6acad3d-8ea3-4295-8d29-09663482c1d0

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemHJsymIffJSymG
import Definitions.hex_dd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoarseLast
import Definitions.hex_da.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamJsymRead
import Definitions.hex_c4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelsTopRowSym
import Theorems.hex_b9.hex_d0.Thm_GlobalTheory_Mem_Col2_TypeLev_mem_badB
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_Mem_Col2_TypeLev_T_notMem
import Theorems.hex_58.hex_6a.Thm_GlobalTheory_Mem_Col2_TypeLev_piT_dvd
import Theorems.hex_11.hex_70.Thm_GlobalTheory_Mem_Col2_TypeLev_under_notMem
import Theorems.hex_cb.hex_5a.Thm_GlobalTheory_Mem_Col2_TypeLev_cmp_base
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_Mem_Col2_TypeLev_exists_nat
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_81.hex_ab.Thm_Formalism_L2_Forms_rSym_rSD
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_8d.hex_a0.Thm_Formalism_UG_P_afsplit_prV_inclE
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_3a.hex_cf.Thm_GlobalTheory_LamRead_lamJsym_read
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6c.hex_0a.Thm_GlobalTheory_Mass_OnePlace_exists_lam
import Theorems.hex_d7.hex_8f.Thm_GlobalTheory_MemXSym_memX
import Theorems.hex_b2.hex_ac.Thm_GlobalTheory_Mem_Col2_TypeLev_exists_gLevH
import Theorems.hex_7c.hex_80.Thm_GlobalTheory_Mem_Col2_TypeLev_exists_lam
import Theorems.hex_7c.hex_49.Thm_GlobalTheory_Mem_Col2_TypeLev_lastDiag_commute
import Theorems.hex_ec.hex_2d.Thm_GlobalTheory_Mem_Col2_TypeLev_locL_eq
import Theorems.hex_a0.hex_a3.Thm_GlobalTheory_Mem_Col2_levGTop_PsymF
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_69.hex_e5.Thm_GlobalTheory_mem_HJsym_iff_JSymG
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
attribute [local instance] GlobalTheory.Mem.Col2.TypeLev.isEmpty_Q
attribute [local instance] GlobalTheory.Mem.Col2.TypeLev.neZero_top
attribute [local instance] GlobalTheory.Mem.Col2.TypeLev.neZero_rankPred
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.Col2.TypeLev
theorem _root_.solution (hPr : (B.primes X).Ok) (u : B.Word) (G : GLoc B.host.F B.host.E B.sp.cm.sig B.host.g) (hG : G.piG = X.piG)
    (hψ : ∀ j v h (w : {w // w ∈ (B.primes X).vGs}), w.1.under (𝓞 B.host.F) = v → ∀ n : ℕ,
      G.psi0 j v h (n : kv B.host.F v) = B.embLL (I.Ch.psi0 w (n : 𝓞 B.fields.E ⧸ w.1.asIdeal)))
    (hχ : ∀ j v h (w : {w // w ∈ (B.primes X).vGs}), w.1.under (𝓞 B.host.F) = v → ∀ (s : Fin B.R.m) (n : ℕ)
      (c : (𝓞 B.fields.E ⧸ w.1.asIdeal)ˣ), (c : 𝓞 B.fields.E ⧸ w.1.asIdeal) = n →
      G.chiB j v h s.1 (n : kv B.host.F v) = B.embLL ((I.Ch.chi s w c : B.LLˣ) : B.LL))
    {J J' T T' f f'} (hJ : J = 1) (hJ' : J' = 1) (S : StepLevel B.host.F B.host.E B.sp.cm.sig (n := B.R.N B.R.m) J T f (badB B))
    (S' : StepLevel B.host.F B.host.E B.sp.cm.sig (n := B.R.N B.R.m - 1) J' T' f' (badB B))
    (hL : ∀ x, x ∈ S.Lb ↔ x ∈ baseL B _ (X.piT u)) (hL' : ∀ x, x ∈ S'.Lb ↔ x ∈ baseL B _ 1)
    (hR : RdLev (E := B.fields.E) B.sp.cm S.U S.chi (badB B) (levGTop I.Ch I.Ps) B.embLL)
    (hR' : RdLev (E := B.fields.E) B.sp.cm S'.U S'.chi (badB B) (rowTyG I.Ch I.Ps) B.embLL) :
    ∃ lamM lamP, ∃ (VM : GLevH S G (fun _ v _ => JSymG (kv B.host.F v) _ B.R.k (rSD B.R) B.R.t true) lamM)
      (VP : GLevH S' G (fun _ v _ => JSymG (kv B.host.F v) _ B.R.k (rSD B.R) B.R.t false) lamP),
      (∀ j v h M, ((lamM j v h M : ℂˣ) : ℂ) = lamSym (G.psi0 j v h) (G.chiB j v h) B.R.k (rSD B.R) B.R.t B.R.m M.1.1) ∧
      (∀ j v h M, ((lamP j v h M : ℂˣ) : ℂ) = lamSym (G.psi0 j v h) (G.chiB j v h) B.R.k (rSD B.R) B.R.t B.R.m M.1.1) ∧
      (∀ j v h, VP.fr j v h = 1) ∧ ∀ j v h, (VM.fr j v h).1 = diagonal fun i => if i.1 + 1 = B.R.N B.R.m then
        G.phi j v h (inclE (F := B.host.F) (v.adicCompletion B.host.F) (X.piT u : B.host.E)) else 1 := by
  obtain ⟨C⟩ := cmp_base hPr G hG
  have hr : B.R.r = B.R.k + 2 * B.R.rS + 1 := (rSym_rSD B.R).symm
  have ht : 0 < B.R.t := B.R.t_odd.pos
  have hn := rank_X'_eq B.R
  have hN := N_m_succ B.R
  have e1 : ∀ j v h x, G.psi0 j v h ((C.e j v h).toRingHom x) = B.embLL (I.Ch.psi0 (C.W j v h) x) := fun j v h x => by
    obtain ⟨n, rfl⟩ := exists_nat hPr _ x
    rw [map_natCast]
    exact hψ j v h _ (C.ov j v h) n
  have e2 : ∀ j v h s, s < B.R.m → ∀ c : (𝓞 B.fields.E ⧸ (C.W j v h).1.asIdeal)ˣ, G.chiB j v h s ((C.e j v h).toRingHom c) =
      B.embLL ((chiAt I.Ch (C.W j v h) s c : B.LLˣ) : B.LL) := fun j v h s hs c => by
    obtain ⟨n, hn⟩ := exists_nat hPr _ c.1
    rw [hn, map_natCast, show chiAt I.Ch (C.W j v h) s = I.Ch.chi ⟨s, hs⟩ (C.W j v h) from dif_pos hs]
    exact hχ j v h _ (C.ov j v h) ⟨s, hs⟩ n c hn
  have hM := fun j v h => by
    letI := (C.W j v h).1.isMaximal
    letI := Ideal.Quotient.field (C.W j v h).1.asIdeal
    exact exists_lam (k := B.R.k) (rS := rSD B.R) (t := B.R.t) (zl := true) (C.e j v h) B.embLL (levGTop I.Ch I.Ps (C.W j v h))
      (lamSym (G.psi0 j v h) (G.chiB j v h) B.R.k (rSD B.R) B.R.t B.R.m)
      (by rw [levGTop_PsymF]; exact GlobalTheory.MemXSym.memX _ _ _ _ _ _ _ _ hr ht (by omega))
      (by
        rw [levGTop_PsymF]
        exact fun M => GlobalTheory.LamRead.lamJsym_read _ _ _ (C.e j v h).toRingHom B.embLL _ _ _ _ _ _ _ _ _ _ _ hr ht (by omega)
          (e1 j v h) (e2 j v h) ⟨M.1, M.2.1⟩)
  have hP := fun j v h => by
    letI := (C.W j v h).1.isMaximal
    letI := Ideal.Quotient.field (C.W j v h).1.asIdeal
    exact exists_lam (k := B.R.k) (rS := rSD B.R) (t := B.R.t) (zl := false) (C.e j v h) B.embLL (rowTyG I.Ch I.Ps (C.W j v h))
      (lamSym (G.psi0 j v h) (G.chiB j v h) B.R.k (rSD B.R) B.R.t B.R.m)
      (GlobalTheory.mem_HJsym_iff_JSymG _ _ _ _ _ _ _ _ hr ht hn)
      (fun M => GlobalTheory.LamRead.lamJsym_read _ _ _ (C.e j v h).toRingHom B.embLL _ _ _ _ _ _ _ _ _ _ _ hr ht hn.ge
          (e1 j v h) (e2 j v h) M)
  choose lamM m1 m2 m3 using hM
  choose lamP p1 p2 p3 using hP
  have hu : ∀ j v h, IsUnit (C.ρ j v h (oToS B.host.F B.host.E (X.piT u))) := fun j v h => by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, C.e_eq, resS_oToS, map_ne_zero_iff _ (C.e j v h).injective, Ne,
      Ideal.Quotient.eq_zero_iff_mem]
    intro h'
    refine under_notMem hPr u h' ?_
    rw [C.ov]
    exact mem_badB.2 ⟨j, h⟩
  obtain ⟨VM, hVM⟩ := exists_gLevH hJ S C (fun _ => mem_badB)
    (fun v hv => locL_eq v hL (T_notMem hPr u hv) (piT_dvd hPr u)) hR _ lamM (fun j v h => lastDiag _ (hu j v h).unit) m2 m3
    fun j v h M hM => lastDiag_commute _ _ hM
  obtain ⟨VP, hVP⟩ := exists_gLevH hJ' S' C (fun _ => mem_badB)
    (fun v hv => locL_eq v hL' (T_notMem hPr u hv) (one_dvd _)) hR' _ lamP (fun j v h => 1) p2 p3
    fun j v h M hM => by rw [map_one]; exact Commute.one_left _
  refine ⟨lamM, lamP, VM, VP, m1, p1, fun j v h => by rw [hVP, map_one], fun j v h => ?_⟩
  rw [hVM]
  refine (Matrix.diagonal_map (map_zero _)).trans (congrArg diagonal (funext fun i => ?_))
  split_ifs
  · refine (C.ρ_eq j v h _).trans (congrArg _ ?_)
    exact Formalism.UG.P.afsplit_prV_inclE v _
  · exact map_one _
end GlobalTheory.Mem.Col2.TypeLev
