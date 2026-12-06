-- Prove2me | solution 1 for GlobalTheory.TermRow.termC_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:01:44.16549+00:00
-- url     : https://prove2.me/submissions/5f943454-1e44-45be-bec6-71a836085683

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_be.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalForm
import Theorems.hex_f8.hex_98.Thm_GlobalTheory_DegAsm_AdaptInv_isAdm_iff
import Theorems.hex_4e.hex_d7.Thm_GlobalTheory_DegAsm_AdaptInv_isFramed_iff
import Theorems.hex_35.hex_1e.Thm_GlobalTheory_HermLat_isUnimod_iff
import Theorems.hex_ad.hex_f6.Thm_GlobalTheory_TermRow_admissibleFrame_congruent_mod_unitriangular
import Theorems.hex_95.hex_87.Thm_GlobalTheory_TermRow_fe_swap
import Theorems.hex_67.hex_cc.Thm_GlobalTheory_TermRow_fl_mapLF
import Theorems.hex_13.hex_04.Thm_GlobalTheory_TermRow_frame_gen
import Theorems.hex_14.hex_dd.Thm_GlobalTheory_TermRow_mem_of_split
import Theorems.hex_cc.hex_53.Thm_GlobalTheory_TermRow_val_of_split
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TypeAsm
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
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.TermRow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : GlobalTheory.TypeAsm.TermC := by
  intro D large₂ X Y u _hStd t N hAd
  obtain ⟨h𝔡, h1, h2⟩ := hAd
  rw [GlobalTheory.DegCnt.NF.IsTerm, GlobalTheory.DegAsm.AdaptInv.isFramed_iff h1 h2, GlobalTheory.DegAsm.AdaptInv.isAdm_iff h1 h2]
  have hne : GlobalTheory.TypeAsm.dI D ≠ ⊥ := h𝔡 ▸ N.𝔡_ne
  have haa : N.aa = fun a => (aaI (GlobalTheory.TypeAsm.dI D) a : Submodule (𝓞 D.host.E) D.host.E) := by
    funext a; simp only [GlobalTheory.DegCnt.NF.aa, GlobalTheory.DegCnt.ipow, h𝔡]
  rw [haa]
  have hγ : t.rep.1.2 ∈ Formalism.HermitianLatticesTheory.isom (Formalism.MainNotions.S.VS D).hT := t.rep.2.2.1
  have hγΛ : Formalism.HermitianLatticesTheory.gmap t.rep.1.2 t.lam' = t.lam := t.rep.2.2.2.1
  obtain ⟨hLift', hAdm, hOK⟩ := t.rep.2.2.2.2
  have hrow := ((Y.rowsOK u).1 t.lam t.mem).2.1
  obtain ⟨f, L, hff, hef, hL, hz, hsplit⟩ := Y.split u t.lam t.mem
  obtain ⟨f1, L1, hff1, hef1, hL1, hz1, hsplit1⟩ := Y.split u t.lam' t.mem'
  have hfl : (Formalism.L2.SG.KappaOffDiagonal.frq X t.rep).fl = Formalism.L2.SG.TermOp.mapFlag t.rep.1.2 hγ (X.Fu u) :=
    fl_mapLF _ hγ _
  set γ := t.rep.1.2 with hγdef
  set G' := Formalism.L2.SG.KappaOffDiagonal.frq X t.rep with hG'
  set G := Formalism.MainNotions.S.lf D (X.Fu u) with hG
  have he' : ∀ b, G'.fl.e b = γ ((X.Fu u).e b) := fun b => by rw [hfl]; rfl

  have hfe : ∀ a b, (Formalism.MainNotions.S.VS D).hT (f a) (G.fl.e b) = if a = b then 1 else 0 := fe_swap hef
  have hval := val_of_split (X.Fu u) (GlobalTheory.TypeAsm.dI D) t.lam L f hff hfe (fun x hx a => (hL x hx a).2) hsplit
  have hmem := mem_of_split (X.Fu u) (GlobalTheory.TypeAsm.dI D) t.lam L f hsplit
  have hzΛ : G.fl.z ∈ t.lam := hrow.2.2.1.1

  have hfe1 := fe_swap hef1
  have hval1 := val_of_split (X.Fu u) (GlobalTheory.TypeAsm.dI D) t.lam' L1 f1 hff1 hfe1 (fun x hx a => (hL1 x hx a).2) hsplit1
  have hmem1 := mem_of_split (X.Fu u) (GlobalTheory.TypeAsm.dI D) t.lam' L1 f1 hsplit1
  have hfe' : ∀ a b, (Formalism.MainNotions.S.VS D).hT (γ (f1 a)) (G'.fl.e b) = if a = b then 1 else 0 := by
    intro a b; rw [he', hγ]; exact hfe1 a b
  have hval' : ∀ c, ∀ y ∈ t.lam, (Formalism.MainNotions.S.VS D).hT (γ (f1 c)) y ∈
      (aaI (GlobalTheory.TypeAsm.dI D) c : Submodule (𝓞 D.host.E) D.host.E) := by
    intro c y hy
    rw [← hγΛ] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    show (Formalism.MainNotions.S.VS D).hT (γ (f1 c)) (γ y') ∈ _
    rw [hγ]; exact hval1 c y' hy'
  have hmem' : ∀ a, ∀ x ∈ aaI (GlobalTheory.TypeAsm.dI D) a, x • G'.fl.e a ∈ t.lam := by
    intro a x hx
    rw [he', ← map_smul, ← hγΛ]
    exact ⟨_, hmem1 a x hx, rfl⟩
  have hz' : G'.fl.z ∈ t.lam := hLift'.1
  have hT := GlobalTheory.TypeAsm.tu_ne D u
  have hframe := frame_gen G hT (GlobalTheory.TypeAsm.dI D) t.lam f hfe hval hmem hzΛ hrow.2.2.2.2
  have hframe' := frame_gen G' hT (GlobalTheory.TypeAsm.dI D) t.lam (fun a => γ (f1 a)) hfe' hval' hmem' hz' hOK.1.2
  refine ⟨⟨?_, hframe, hframe'⟩, admissibleFrame_congruent_mod_unitriangular G G' hT hT (GlobalTheory.TypeAsm.dI D) hne t.lam _ (fun a => γ (f1 a)) hfe' hval'
    hmem hzΛ hmem' hz' hframe' hOK.1 hAdm⟩
  refine (GlobalTheory.HermLat.isUnimod_iff _ _).2 ⟨hrow.1, ?_⟩
  rw [show (GlobalTheory.TypeAsm.HV D).B.flip = (Formalism.MainNotions.S.VS D).hT from LinearMap.flip_flip _]
  exact hrow.2.1
