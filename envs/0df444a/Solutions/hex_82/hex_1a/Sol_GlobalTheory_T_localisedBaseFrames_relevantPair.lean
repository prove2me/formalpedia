-- Prove2me | solution 1 for GlobalTheory.T.localisedBaseFrames_relevantPair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:36:41.850856+00:00
-- url     : https://prove2.me/submissions/1ea377bb-10f5-4d88-bc59-5a642bc09afb

import Mathlib
import Definitions.hex_9b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRelevantPair
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRelevantPairStatement
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_dc.hex_3c.Thm_Formalism_L2_SG_Pf_AtPt_cj_alg
import Theorems.hex_77.hex_d2.Thm_Formalism_L2_SG_Pf_AtPt_frFac_eq
import Theorems.hex_e0.hex_d3.Thm_Formalism_L2_SG_Pf_AtPt_nu_eq
import Theorems.hex_6d.hex_5e.Thm_Formalism_L2_SG_Pf_AtPt_pSig_map
import Theorems.hex_01.hex_8b.Thm_Formalism_L2_SG_Pf_AtPt_pTau_map
import Theorems.hex_f6.hex_4e.Thm_Formalism_L2_SG_Pf_AtPt_ptEntry_eq
import Theorems.hex_91.hex_fc.Thm_Formalism_L2_SG_Pf_AtPt_yP_ne
import Theorems.hex_e8.hex_db.Thm_Formalism_L2_SG_Pf_AtPt_zhatOM_eq
import Theorems.hex_1f.hex_cc.Thm_Formalism_L2_SG_Pf_BBTie_formP_bc
import Theorems.hex_98.hex_6e.Thm_Formalism_L2_SG_Pf_LocFacts_isUnit_localConstant
import Theorems.hex_19.hex_e1.Thm_GlobalTheory_LocBaseRel_dl_scaled
import Theorems.hex_20.hex_9d.Thm_GlobalTheory_LocBaseRel_finrank_eq
import Theorems.hex_ba.hex_05.Thm_GlobalTheory_LocBaseRel_frame_ex
import Theorems.hex_ee.hex_51.Thm_GlobalTheory_LocBaseRel_normsOK_of
import Theorems.hex_b7.hex_9b.Thm_GlobalTheory_LocalBlockEntries_modBlocks_some
import Theorems.hex_a9.hex_9b.Thm_GlobalTheory_RelGPoint_relG_of_point
import Theorems.hex_36.hex_92.Thm_P2M_Formalism_L2_SG_Pf_AtPt_ptMat_apply__531ebdec1b43
import Theorems.hex_fa.hex_11.Thm_P2M_GlobalTheory_LocalBlockEntries_ptEntryL_eq__be3501649540
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
end Formalism.L2.SG.TermLoc
end
end
section
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
namespace Formalism.BasicNotions.Examples₂
section Generic
variable {R : Ranks} (H : Host R)
end Generic
end Formalism.BasicNotions.Examples₂
end
end
section
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
namespace Formalism.BasicNotions.Examples₂
section Generic
variable {R : Ranks} (H : Host R)
end Generic
end Formalism.BasicNotions.Examples₂
end
end
section
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
namespace Formalism.BasicNotions.Examples₂
section Generic
variable {R : Ranks} (H : Host R)
end Generic
end Formalism.BasicNotions.Examples₂
end
end
section
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
namespace Formalism.BasicNotions.Examples₂
section Generic
variable {R : Ranks} (H : Host R)
end Generic
end Formalism.BasicNotions.Examples₂
end
end
section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
end Formalism.L2.SG.TermLoc
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LocBaseRel
variable {D : D7}
theorem gv_ne_of (Z : LocDat D) (p : PlF D) (n n' : ℕ) (F : LFlag (VS D) D.R.rS ((n : ℕ) : D.host.E))
    (F' : LFlag (VS D) D.R.rS ((n' : ℕ) : D.host.E)) (P : Formalism.MainNotions.S.LocNG.FPair (locH Z p) D.R.rS) :
    P.A.f = scaled Z p (frame F) → P.B.f = scaled Z p (frame F') → P.A.T = (n : (D.s.atP p).Fp) →
      P.B.T = (n' : (D.s.atP p).Fp) → Gval F F' ≠ 0 → P.Gv ≠ 0 := by
  intro hA hB hT hT' hG
  have hl1 : D.R.rS + 1 ≤ D.R.rS + 1 := le_refl _
  have hl0 : D.R.rS ≤ D.R.rS + 1 := Nat.le_succ _
  have e1 := dl_scaled Z p F F' (D.R.rS + 1) hl1
  have e0 := dl_scaled Z p F F' D.R.rS hl0
  have hlast : frFac Z.δ p (Fin.castLE hl1 (Fin.last D.R.rS)) = 1 := by
    have h1 : Fin.castLE hl1 (Fin.last D.R.rS) = Fin.last D.R.rS := Fin.ext rfl
    rw [h1]
    simp [frFac]
  have hc1 : (∏ i : Fin (D.R.rS + 1), (Z.M p).L.cj (frFac Z.δ p (Fin.castLE hl1 i)) *
      frFac Z.δ p (Fin.castLE hl1 i)) =
      ∏ i : Fin D.R.rS, (Z.M p).L.cj (frFac Z.δ p (Fin.castLE hl0 i)) * frFac Z.δ p (Fin.castLE hl0 i) := by
    rw [Fin.prod_univ_castSucc, hlast, map_one, one_mul, mul_one]
    rfl
  have hU : ∀ a, IsUnit (frFac Z.δ p a) := by
    intro a
    have h := (Formalism.L2.SG.Pf.LocFacts.isUnit_localConstant p Z).pow (D.R.rS - a.val)
    exact h.ringInverse
  have hcU : IsUnit (∏ i : Fin D.R.rS, (Z.M p).L.cj (frFac Z.δ p (Fin.castLE hl0 i)) *
      frFac Z.δ p (Fin.castLE hl0 i)) :=
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
      (fun i _ => ((hU _).map (Z.M p).L.cj).mul (hU _))
  have key : P.Gv = ((∏ i : Fin D.R.rS, (Z.M p).L.cj (frFac Z.δ p (Fin.castLE hl0 i)) *
      frFac Z.δ p (Fin.castLE hl0 i)) * (Z.M p).L.cj (∏ i : Fin D.R.rS,
        (Z.M p).L.cj (frFac Z.δ p (Fin.castLE hl0 i)) * frFac Z.δ p (Fin.castLE hl0 i))) *
      (D.s.atP p).ιE (Gval F F') := by
    simp only [Formalism.MainNotions.S.LocNG.FPair.Gv, Formalism.MainNotions.S.Loc.HermSp.Gdet, Formalism.MainNotions.S.Loc.HermSp.normE]
    rw [hA, hB, hT, hT', e1, e0, hc1]
    simp only [Gval, Formalism.MainNotions.S.Gflag, map_sub, map_mul, cj_iota (Z.hcj p), map_natCast]
    ring
  rw [key]
  intro h0
  rw [(hcU.mul (hcU.map (Z.M p).L.cj)).mul_right_eq_zero] at h0
  exact (map_ne_zero (D.s.atP p).ιE).mpr hG h0
end GlobalTheory.LocBaseRel
end
end
section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace BBTie
section Units
variable (Z : LocDat D) (p : PlF D)
end Units
end BBTie
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace BBTie
section Units
variable (Z : LocDat D) (p : PlF D)
end Units
end BBTie
end Formalism.L2.SG.Pf
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LocalBlockEntries
open Formalism.L2.SG.Pf.AtPt
theorem mapBlocks_snd' {A B : Type} (f : ℕ → ℕ → A → B) : ∀ (l : List (A × ℕ)) (a : ℕ),
    (mapBlocks f a l).map Prod.snd = l.map Prod.snd
  | [], _ => rfl
  | (t, s) :: l, a => by simp [mapBlocks, mapBlocks_snd' f l (a + s)]
end GlobalTheory.LocalBlockEntries
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LocalBlockEntries
open Formalism.L2.SG.Pf.AtPt
theorem modBlocks_map' {A S : Type} [CommRing S] (f : ℕ → ℕ → A → S) :
    ∀ (l : List (A × ℕ)) (a : ℕ) (L : List (Sˣ × ℕ+)),
    modBlocks f a l = some L → L.map (fun b => ((b.1 : S), (b.2 : ℕ))) = mapBlocks f a l
  | [], a, L, h => by
    simp only [modBlocks, Option.some.injEq] at h
    subst h; rfl
  | (t, s) :: l, a, L, h => by
    simp only [modBlocks] at h
    split_ifs at h with hu
    obtain ⟨L1, hL1, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [List.map_cons, mapBlocks, modBlocks_map' f l (a + s) L1 hL1]
    rfl
end GlobalTheory.LocalBlockEntries
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.AtPt
theorem GlobalTheory.LocOver.isPoint_of_scaled : ∀ (D : D7) (Z : LocDat D) (p : PlF D) {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') (w : Point D.host.E (D.R.rS + 1)) (P : Formalism.MainNotions.S.LocNG.FPair (locH Z p) D.R.rS), ZhatOM (ZhatL F F') = ptMat w → P.A.f = scaled Z p (frame F) → P.B.f = scaled Z p (frame F') → P.IsPoint := by
  intro D Z p T T' F F' w P hZ hA hB
  let fB : ℕ → ℕ → D.host.E → (D.s.atP p).Ep := fun a s t =>
    algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((yP Z p)⁻¹ ^ nu D.R.rS a (a + s - 1)) * (D.s.atP p).ιE t
  have hunit : ∀ b ∈ w.1, ∀ a' s, IsUnit (fB a' s b.1) := fun b hb a' s =>
    (Formalism.L2.SG.Pf.BBTie.bt_alg_unit p (pow_ne_zero _ (inv_ne_zero (yP_ne Z p)))).mul
      (Formalism.L2.SG.Pf.BBTie.bt_iota_unit p (w.2.1 b hb).1)
  obtain ⟨L, hL⟩ := GlobalTheory.LocalBlockEntries.modBlocks_some fB w.1 1 (fun b hb => (w.2.1 b hb).2) hunit
  have hLm := GlobalTheory.LocalBlockEntries.modBlocks_map' fB w.1 1 L hL
  have hsize : (L.map (fun b => (b.2 : ℕ))).sum = D.R.rS + 1 := by
    have := congrArg (List.map Prod.snd) hLm
    rw [List.map_map, GlobalTheory.LocalBlockEntries.mapBlocks_snd'] at this
    rw [← w.2.2, ← this]; rfl
  refine ⟨⟨L, hsize⟩, fun a b => ?_⟩
  have hR : (⟨L, hsize⟩ : Formalism.MainNotions.S.Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)).mat a b =
      if b = sgF w a then fB (1 + pSt w.1 a.val) (pSz w.1 a.val) (pTau w.1 a.val) else 0 := by
    simp only [Formalism.MainNotions.S.Loc.Pt.mat]
    rw [GlobalTheory.LocalBlockEntries.ptEntryL_eq', hLm, ptEntry_eq, pSig_map, pTau_map _ _ _ _ (by rw [w.2.2]; exact a.2)]
    simp only [sgF, Fin.ext_iff]
  rw [hR]
  have hZab := congrFun (congrFun hZ a) b
  rw [zhatOM_eq, ptMat_apply'] at hZab
  simp only [Sg, Matrix.mul_diagonal] at hZab
  have hL1 : (locH Z p).Zhat P.A.f P.B.f a b =
      frFac Z.δ p b * (D.s.atP p).cj (frFac Z.δ p a) * (D.s.atP p).ιE (ZhatL F F' a b) := by
    simp only [Formalism.MainNotions.S.Loc.HermSp.Zhat, Matrix.of_apply, locH, locHerm, hA, hB, GlobalTheory.LocOver.scaled]
    rw [Formalism.L2.SG.Pf.BBTie.formP_bc, Z.hcj p]
    rfl
  rw [hL1, frFac_eq, frFac_eq, cj_alg]
  have key : ∀ (X Y : (D.s.atP p).Ep) (z : D.host.E), (-1 : (D.s.atP p).Ep) ^ (D.R.rS - b.val) * (X * Y * (D.s.atP p).ιE z) =
      X * Y * (D.s.atP p).ιE (z * (-1) ^ (D.R.rS - b.val)) := by
    intro X Y z; rw [map_mul, map_pow, map_neg, map_one]; ring
  rw [key, hZab]
  split_ifs with hb
  · subst hb
    simp only [fB]
    rw [nu_eq, pow_add, map_mul]
    ring
  · rw [map_zero, mul_zero]
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LocBaseRel
variable {D : D7}
theorem atBase_relG : ∀ (D : D7) (Z : LocDat D), ∀ (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1))
    (F00 : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F'0 : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)),
    ZhatOM (ZhatL F00 F'0) = ptMat w → Gval F00 F'0 ≠ 0 → ∀ p : PlF D,
      (∃ P, AtBase Z p F00 F'0 (Tu D u) (Tu D u') P) ∧
        ∀ P, AtBase Z p F00 F'0 (Tu D u) (Tu D u') P → P.RelG (LocNG.theta (Z.M p)) := by
  intro D Z u u' w F00 F'0 hw hG p
  have hn : Tu D u ≠ 0 := (D.mem u).A.T_prime.ne_zero
  have hn' : Tu D u' ≠ 0 := (D.mem u').A.T_prime.ne_zero
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA1, hA2⟩ := frame_ex Z p (Tu D u) hn F00
    obtain ⟨B, hB1, hB2⟩ := frame_ex Z p (Tu D u') hn' F'0
    exact ⟨⟨A, B⟩, hA1, hB1, hA2, hB2⟩
  · rintro P ⟨h1, h2, h3, h4⟩
    exact GlobalTheory.RelGPoint.relG_of_point (Z.M p) (Z.agree p).1 (locH Z p) D.R.rS D.R.k P (finrank_eq p)
      (GlobalTheory.LocOver.isPoint_of_scaled D Z p F00 F'0 w P hw h1 h2) (normsOK_of Z p u u' P h3 h4)
      (gv_ne_of Z p (Tu D u) (Tu D u') F00 F'0 P h1 h2 h3 h4 hG)
end GlobalTheory.LocBaseRel
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (Z : LocDat D), ∀ (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1)) (F00 : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F'0 : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)), ZhatOM (ZhatL F00 F'0) = ptMat w → Gval F00 F'0 ≠ 0 → ∀ p : PlF D, (∃ P, AtBase Z p F00 F'0 (Tu D u) (Tu D u') P) ∧ ∀ P, AtBase Z p F00 F'0 (Tu D u) (Tu D u') P → P.RelG (LocNG.theta (Z.M p)) := by
  first | exact @GlobalTheory.LocBaseRel.atBase_relG | exact GlobalTheory.LocBaseRel.atBase_relG | (intros; apply GlobalTheory.LocBaseRel.atBase_relG <;> assumption)
