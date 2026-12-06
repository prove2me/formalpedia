-- Prove2me | solution 1 for GlobalTheory.T.exists_subgroup_unitriangular_pairs_keeping_doubleCoset
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:08:33.415917+00:00
-- url     : https://prove2.me/submissions/dacdc7b0-6652-4001-9073-408fb20d29cf

import Mathlib
import Definitions.hex_e0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubgroupUnitriangularPairsKeepingDoubleCos
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_fd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubgroupUnitriangularPairsKeepingDoubleCosStatement
import Theorems.hex_5f.hex_4c.Thm_GlobalTheory_KeyGroup_keyEq_left
import Theorems.hex_c6.hex_a3.Thm_GlobalTheory_KeyGroup_keyEq_refl
import Theorems.hex_04.hex_35.Thm_GlobalTheory_KeyGroup_keyEq_right
import Theorems.hex_99.hex_38.Thm_GlobalTheory_KeyGroup_keyEq_symm
import Theorems.hex_d4.hex_4d.Thm_GlobalTheory_KeyGroup_keyEq_trans
import Theorems.hex_70.hex_11.Thm_GlobalTheory_KeyGroup_keyEq_transport
import Theorems.hex_d5.hex_ed.Thm_GlobalTheory_Unfold_Model_gmap_mul
import Theorems.hex_8c.hex_bb.Thm_GlobalTheory_Unfold_Model_unitriangular_lattice_stabiliser_sub_frame_automorphisms
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
variable {Λ F}
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
variable {Λ F}
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
variable {Λ F}
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
variable {Λ F}
variable (Λ F)
variable {Λ F}
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.KeyGroup
theorem keyStab_subgroup : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (t : TauC Y u u'),
    ∃ B : Subgroup (GV D × GV D), (∀ b, b ∈ B ↔ b.1 ∈ Aut0 (lf D (X.Fu u)) t.lam ∧
      b.2 ∈ Aut0 (lf D (X.Fu u')) t.lam' ∧
      KeyEq (lf D (X.Fu u)) (lf D (X.Fu u')) t.lam t.lin (b.1 * t.lin * b.2⁻¹)) ∧
    (∀ n ∈ NLam t.lam (lf D (X.Fu u)), ∀ n' ∈ NLam t.lam' (lf D (X.Fu u')), (n, n') ∈ B) ∧
    ∀ a₁ ∈ Aut0 (lf D (X.Fu u)) t.lam, ∀ a₂ ∈ Aut0 (lf D (X.Fu u)) t.lam,
      ∀ a₁' ∈ Aut0 (lf D (X.Fu u')) t.lam', ∀ a₂' ∈ Aut0 (lf D (X.Fu u')) t.lam',
      (KeyEq (lf D (X.Fu u)) (lf D (X.Fu u')) t.lam (a₁ * t.lin * a₁'⁻¹) (a₂ * t.lin * a₂'⁻¹) ↔
        (a₁⁻¹ * a₂, a₁'⁻¹ * a₂') ∈ B) := by
  intro D X Y u u' t
  have hγ : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  have hγΛ : Formalism.HermitianLatticesTheory.gmap t.lin t.lam' = t.lam := t.rep.2.2.2.1
  have hS : ∀ b₁ ∈ Aut0 (lf D (X.Fu u)) t.lam, ∀ b₂ ∈ Aut0 (lf D (X.Fu u')) t.lam',
      b₁ * t.lin * b₂⁻¹ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧ Formalism.HermitianLatticesTheory.gmap (b₁ * t.lin * b₂⁻¹) t.lam' = t.lam := by
    intro b₁ h₁ b₂ h₂
    refine ⟨(Formalism.HermitianLatticesTheory.isom _).mul_mem ((Formalism.HermitianLatticesTheory.isom _).mul_mem h₁.1.1 hγ) ((Formalism.HermitianLatticesTheory.isom _).inv_mem h₂.1.1), ?_⟩
    have h₂' : b₂⁻¹ ∈ Aut0 (lf D (X.Fu u')) t.lam' := (flagLatticeAutomorphismGroup _ _).inv_mem h₂
    rw [GlobalTheory.Unfold.Model.gmap_mul, GlobalTheory.Unfold.Model.gmap_mul, h₂'.2, hγΛ, h₁.2]
  let B : Subgroup (GV D × GV D) :=
  { carrier := {b | b.1 ∈ Aut0 (lf D (X.Fu u)) t.lam ∧ b.2 ∈ Aut0 (lf D (X.Fu u')) t.lam' ∧
      KeyEq (lf D (X.Fu u)) (lf D (X.Fu u')) t.lam t.lin (b.1 * t.lin * b.2⁻¹)}
    one_mem' := ⟨(flagLatticeAutomorphismGroup _ _).one_mem, (flagLatticeAutomorphismGroup _ _).one_mem, by
      show KeyEq _ _ _ t.lin (1 * t.lin * 1⁻¹)
      rw [inv_one, one_mul, mul_one]; exact keyEq_refl _ _ _ _⟩
    mul_mem' := by
      rintro ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ ⟨hb₁, hb₂, kb⟩ ⟨hc₁, hc₂, kc⟩
      refine ⟨(flagLatticeAutomorphismGroup _ _).mul_mem hb₁ hc₁, (flagLatticeAutomorphismGroup _ _).mul_mem hb₂ hc₂, ?_⟩
      show KeyEq _ _ _ t.lin (b₁ * c₁ * t.lin * (b₂ * c₂)⁻¹)
      have k := keyEq_transport hb₁ hb₂ hγ (hS c₁ hc₁ c₂ hc₂).1 kc
      have e : b₁ * (c₁ * t.lin * c₂⁻¹) * b₂⁻¹ = b₁ * c₁ * t.lin * (b₂ * c₂)⁻¹ := by group
      rw [e] at k
      exact keyEq_trans hγ (hS b₁ hb₁ b₂ hb₂).1 hγΛ (hS b₁ hb₁ b₂ hb₂).2 kb k
    inv_mem' := by
      rintro ⟨b₁, b₂⟩ ⟨hb₁, hb₂, kb⟩
      have hi₁ : b₁⁻¹ ∈ Aut0 (lf D (X.Fu u)) t.lam := (flagLatticeAutomorphismGroup _ _).inv_mem hb₁
      have hi₂ : b₂⁻¹ ∈ Aut0 (lf D (X.Fu u')) t.lam' := (flagLatticeAutomorphismGroup _ _).inv_mem hb₂
      refine ⟨hi₁, hi₂, ?_⟩
      show KeyEq _ _ _ t.lin (b₁⁻¹ * t.lin * b₂⁻¹⁻¹)
      have k := keyEq_transport hi₁ hi₂ hγ (hS b₁ hb₁ b₂ hb₂).1 kb
      have e : b₁⁻¹ * (b₁ * t.lin * b₂⁻¹) * b₂⁻¹⁻¹ = t.lin := by group
      rw [e] at k
      exact keyEq_symm (hS _ hi₁ _ hi₂).1 hγ (hS _ hi₁ _ hi₂).2 hγΛ k }
  refine ⟨B, fun b => Iff.rfl, ?_, ?_⟩
  · intro n hn n' hn'
    have ha := GlobalTheory.Unfold.Model.unitriangular_lattice_stabiliser_sub_frame_automorphisms _ _ hn
    have ha' := GlobalTheory.Unfold.Model.unitriangular_lattice_stabiliser_sub_frame_automorphisms _ _ hn'
    refine ⟨ha, ha', ?_⟩
    show KeyEq _ _ _ t.lin (n * t.lin * n'⁻¹)
    have hinv : n'⁻¹ ∈ NLam t.lam' (lf D (X.Fu u')) := Formalism.L2.SG.Pf.nlam_inv hn'
    have k1 := keyEq_right (F := lf D (X.Fu u)) hγ hγΛ hinv
    have h2 := hS 1 (flagLatticeAutomorphismGroup _ _).one_mem n' ha'
    rw [one_mul] at h2
    have k2 := keyEq_left (F0' := X.Fu u') h2.1 hn
    rw [← mul_assoc] at k2
    exact keyEq_trans hγ h2.1 hγΛ h2.2 k1 k2
  · intro a₁ h₁ a₂ h₂ a₁' h₁' a₂' h₂'
    have hm : a₁⁻¹ * a₂ ∈ Aut0 (lf D (X.Fu u)) t.lam := (flagLatticeAutomorphismGroup _ _).mul_mem ((flagLatticeAutomorphismGroup _ _).inv_mem h₁) h₂
    have hm' : a₁'⁻¹ * a₂' ∈ Aut0 (lf D (X.Fu u')) t.lam' :=
      (flagLatticeAutomorphismGroup _ _).mul_mem ((flagLatticeAutomorphismGroup _ _).inv_mem h₁') h₂'
    constructor
    · intro k
      refine ⟨hm, hm', ?_⟩
      show KeyEq _ _ _ t.lin (a₁⁻¹ * a₂ * t.lin * (a₁'⁻¹ * a₂')⁻¹)
      have k' := keyEq_transport ((flagLatticeAutomorphismGroup _ _).inv_mem h₁) ((flagLatticeAutomorphismGroup _ _).inv_mem h₁') (hS _ h₁ _ h₁').1
        (hS _ h₂ _ h₂').1 k
      have e1 : a₁⁻¹ * (a₁ * t.lin * a₁'⁻¹) * a₁'⁻¹⁻¹ = t.lin := by group
      have e2 : a₁⁻¹ * (a₂ * t.lin * a₂'⁻¹) * a₁'⁻¹⁻¹ = a₁⁻¹ * a₂ * t.lin * (a₁'⁻¹ * a₂')⁻¹ := by group
      rw [e1, e2] at k'
      exact k'
    · intro hk
      obtain ⟨-, -, k⟩ := hk
      have k0 : KeyEq (lf D (X.Fu u)) (lf D (X.Fu u')) t.lam t.lin (a₁⁻¹ * a₂ * t.lin * (a₁'⁻¹ * a₂')⁻¹) := k
      have k' := keyEq_transport h₁ h₁' hγ (hS _ hm _ hm').1 k0
      have e2 : a₁ * (a₁⁻¹ * a₂ * t.lin * (a₁'⁻¹ * a₂')⁻¹) * a₁'⁻¹ = a₂ * t.lin * a₂'⁻¹ := by group
      rw [e2] at k'
      exact k'
end GlobalTheory.KeyGroup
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
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (t : TauC Y u u'), ∃ B : Subgroup (GV D × GV D), (∀ b, b ∈ B ↔ b.1 ∈ Aut0 (lf D (X.Fu u)) t.lam ∧ b.2 ∈ Aut0 (lf D (X.Fu u')) t.lam' ∧ KeyEq (lf D (X.Fu u)) (lf D (X.Fu u')) t.lam t.lin (b.1 * t.lin * b.2⁻¹)) ∧ (∀ n ∈ NLam t.lam (lf D (X.Fu u)), ∀ n' ∈ NLam t.lam' (lf D (X.Fu u')), (n, n') ∈ B) ∧ ∀ a₁ ∈ Aut0 (lf D (X.Fu u)) t.lam, ∀ a₂ ∈ Aut0 (lf D (X.Fu u)) t.lam, ∀ a₁' ∈ Aut0 (lf D (X.Fu u')) t.lam', ∀ a₂' ∈ Aut0 (lf D (X.Fu u')) t.lam', (KeyEq (lf D (X.Fu u)) (lf D (X.Fu u')) t.lam (a₁ * t.lin * a₁'⁻¹) (a₂ * t.lin * a₂'⁻¹) ↔ (a₁⁻¹ * a₂, a₁'⁻¹ * a₂') ∈ B) := by
  first | exact @GlobalTheory.KeyGroup.keyStab_subgroup | exact GlobalTheory.KeyGroup.keyStab_subgroup | (intros; apply GlobalTheory.KeyGroup.keyStab_subgroup <;> assumption)
