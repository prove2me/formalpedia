-- Prove2me | solution 1 for GlobalTheory.T.artin_rees_closed_system
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:28:39.846942+00:00
-- url     : https://prove2.me/submissions/334ca354-1903-45af-b14c-cc3debed11e2

import Mathlib
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_c5.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystemStatement
import Theorems.hex_4c.hex_e8.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_const_mono
import Theorems.hex_68.hex_2f.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_exists_const_of_finite
import Theorems.hex_5a.hex_90.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_isUnit_resO_basicOpen
import Theorems.hex_3d.hex_91.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_le_of_secs_basicOpen
import Theorems.hex_87.hex_3d.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_map_toFunctions_res
import Theorems.hex_c5.hex_6f.Thm_GlobalTheory_CompanionTheory_GE_ArtinRees_sat_add
import Theorems.hex_a3.hex_88.Thm_GlobalTheory_CompanionTheory_GE_Comb_map_inj
import Theorems.hex_8f.hex_d8.Thm_GlobalTheory_CompanionTheory_GE_Comb_map_pow_le
import Theorems.hex_8b.hex_96.Thm_GlobalTheory_CompanionTheory_GE_Comb_map_restrict
import Theorems.hex_00.hex_70.Thm_GlobalTheory_CompanionTheory_GE_Comb_powSub_anti
import Theorems.hex_eb.hex_5d.Thm_GlobalTheory_CompanionTheory_GE_Comb_qc_inf
import Theorems.hex_60.hex_e0.Thm_GlobalTheory_CompanionTheory_GE_Comb_qc_map
import Theorems.hex_f9.hex_93.Thm_GlobalTheory_CompanionTheory_GE_Comb_qc_pow
import Theorems.hex_80.hex_38.Thm_GlobalTheory_CompanionTheory_GE_Comb_qc_pullback
import Theorems.hex_57.hex_5d.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_add
import Theorems.hex_bc.hex_4e.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_eq_univ_of_supportedIn
import Theorems.hex_29.hex_d6.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_inf
import Theorems.hex_34.hex_8f.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_mono
import Theorems.hex_fc.hex_9a.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_smul
import Theorems.hex_68.hex_0c.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_sub
import Theorems.hex_82.hex_76.Thm_GlobalTheory_CompanionTheory_GE_Comb_supportedIn_of_secs_eq_univ
import Theorems.hex_a6.hex_16.Thm_GlobalTheory_CompanionTheory_GE_Comb_sys_anti
import Theorems.hex_0e.hex_c6.Thm_GlobalTheory_CompanionTheory_GE_Comb_sys_iter
import Theorems.hex_78.hex_91.Thm_GlobalTheory_CompanionTheory_GE_SupSecs_sumMap_app
import Theorems.hex_17.hex_43.Thm_GlobalTheory_CompanionTheory_GE_SupSecs_sumMap_app_add
import Theorems.hex_ab.hex_7a.Thm_GlobalTheory_CompanionTheory_GE_SupSecs_sup_eq_imageSubobject
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_CompanionTheory_GE_le_iff_secs_subset
import Theorems.hex_68.hex_f5.Thm_GlobalTheory_CompanionTheory_GE_powSub_succ_le
import Theorems.hex_d0.hex_73.Thm_GlobalTheory_CompanionTheory_GE_secs_map_arrow
import Theorems.hex_eb.hex_0f.Thm_GlobalTheory_CompanionTheory_GE_secs_powSub
import Theorems.hex_88.hex_22.Thm_GlobalTheory_CompanionTheory_GE_secs_pullback_arrow
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_T_proper_inf_ideal_sheaves
import Theorems.hex_00.hex_35.Thm_GroundTheory_Arith_SchemeCoh_resF_app
import Theorems.hex_d6.hex_b6.Thm_P2M_GlobalTheory_CompanionTheory_GE_Comb_map_sup__a0755a84a7e8
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Sections
end Sections
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Colimits
variable {J : Type w} [Category.{w'} J]
set_option backward.isDefEq.respectTransparency false
end Colimits
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Colimits
variable {J : Type w} [Category.{w'} J]
end Colimits
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Colimits
variable {J : Type w} [Category.{w'} J]
variable [Small.{u} J]
end Colimits
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE
open SupSecs
theorem supsecs {X : Scheme.{0}} {E : X.Modules} (hE : E.IsQuasicoherent) (S T : Subobject E)
    (hS : (S : X.Modules).IsQuasicoherent) (hT : (T : X.Modules).IsQuasicoherent) :
    ((S ⊔ T : Subobject E) : X.Modules).IsQuasicoherent ∧
      ∀ V : X.Opens, IsAffineOpen V →
        secs (S ⊔ T) V = {x | ∃ s ∈ secs S V, ∃ t ∈ secs T V, x = s + t} := by
  rw [sup_eq_imageSubobject]
  refine ⟨GlobalTheory.QCoh.isQuasicoherent_of_iso (imageSubobjectIso (sumMap S T)).symm, fun V hV ↦ ?_⟩
  have hr : secs (imageSubobject (sumMap S T)) V = Set.range ((sumMap S T).app V) := by
    have harrow : (imageSubobject (sumMap S T)).arrow =
        (imageSubobjectIso (sumMap S T)).hom ≫ image.ι (sumMap S T) :=
      (imageSubobject_arrow (sumMap S T)).symm
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := GlobalTheory.QCoh.surjective_factorThruImage_app (sumMap S T) hV
        ((imageSubobjectIso (sumMap S T)).hom.app V a)
      refine ⟨b, ?_⟩
      rw [harrow, ← GlobalTheory.QCoh.app_app, ← hb, GlobalTheory.QCoh.app_app, image.fac]
    · rintro ⟨b, rfl⟩
      refine ⟨(factorThruImageSubobject (sumMap S T)).app V b, ?_⟩
      rw [GlobalTheory.QCoh.app_app, imageSubobject_arrow_comp]
  rw [hr]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, sumMap_app S T V y⟩
  · rintro ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    exact ⟨_, sumMap_app_add S T V s t⟩
end GlobalTheory.CompanionTheory.GE
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
lemma modular (hE : E.IsQuasicoherent) {a b c : Subobject E} (ha : QC a) (hb : QC b) (hac : a ≤ c) :
    (a ⊔ b) ⊓ c ≤ a ⊔ (b ⊓ c) := by
  rw [GlobalTheory.CompanionTheory.GE.le_iff_secs_subset]
  intro U x hx
  rw [secs_inf, (GlobalTheory.CompanionTheory.GE.supsecs hE a b ha hb).2 _ U.2] at hx
  obtain ⟨⟨s, hs, t, ht, rfl⟩, hxc⟩ := hx
  have hsc := secs_mono hac _ hs
  have htc : t ∈ secs c U := by
    have := secs_sub hxc hsc
    simpa using this
  exact secs_add (secs_mono le_sup_left _ hs)
    (secs_mono le_sup_right _ ((secs_inf b c U).symm ▸ ⟨ht, htc⟩))
end
end GlobalTheory.CompanionTheory.GE.Comb
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
lemma sys_le (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) {D : Subobject E} (hD : QC D) {c : ℕ}
    (hc : ∀ e, S (e + c) ≤ D ⊔ powSub I E (e + 1)) (e : ℕ) :
    S (e + c) ≤ (D ⊓ S e) ⊔ powSub I E (e + 1) := by
  have h1 : S (e + c) ≤ (powSub I E (e + 1) ⊔ D) ⊓ S e :=
    le_inf (by rw [sup_comm]; exact hc e) (sys_anti hS (by omega))
  refine h1.trans ((modular hE (qc_pow I hE _) hD (hS.pow_le e)).trans ?_)
  rw [sup_comm]
end
end GlobalTheory.CompanionTheory.GE.Comb
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
variable {D : Subobject E}
lemma alg_of (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) (hD : QC D)
    {c k : ℕ} (hc : ∀ e, S (e + c) ≤ D ⊔ powSub I E (e + 1))
    (hprop : ∀ T₁ T₂ : X.IdealSheafData, IsProper (T₁.subschemeι ≫ (X ↘ Spec (.of A))) →
      IsProper (T₂.subschemeι ≫ (X ↘ Spec (.of A))) →
      IsProper ((T₁ ⊓ T₂).subschemeι ≫ (X ↘ Spec (.of A))))
    (halg : Alg I (D : X.Modules) (restrictSys I D S k)) (hPD : PropSupp A D) : Alg I E S := by
  obtain ⟨B', hB'q, hB'P, hB'⟩ := halg
  refine ⟨(Subobject.map D.arrow).obj B', qc_map hB'q, ?_, fun e => ?_⟩
  · obtain ⟨T₁, h1, s1⟩ := hPD
    obtain ⟨T₂, h2, s2⟩ := hB'P
    refine ⟨T₁ ⊓ T₂, hprop T₁ T₂ h1 h2, supportedIn_of_secs_eq_univ hE (qc_map hB'q) fun U hU hd => ?_⟩
    have d1 : Disjoint (U : Set X) (T₁.support : Set X) :=
      hd.mono_right (Scheme.IdealSheafData.support_antitone inf_le_left)
    have d2 : Disjoint (U : Set X) (T₂.support : Set X) :=
      hd.mono_right (Scheme.IdealSheafData.support_antitone inf_le_right)
    have e1 := secs_eq_univ_of_supportedIn hE hD s1 hU d1
    have e2 := secs_eq_univ_of_supportedIn hD hB'q s2 hU d2
    rw [GlobalTheory.CompanionTheory.GE.secs_map_arrow, e2, Set.image_univ]
    exact e1
  · have hmap : (Subobject.map D.arrow).obj B' ⊔
        (Subobject.map D.arrow).obj (powSub I (D : X.Modules) (e + 1)) =
        (D ⊓ S (e + k)) ⊔ (Subobject.map D.arrow).obj (powSub I (D : X.Modules) (e + 1)) := by
      rw [← map_sup', hB' e, map_restrict]
    have hQ := map_pow_le I hE hD (e + 1)
    apply le_antisymm
    · refine sup_le ?_ (hS.pow_le e)
      refine le_sup_left.trans (hmap.le.trans (sup_le ?_ (hQ.trans (hS.pow_le e))))
      exact inf_le_right.trans (sys_anti hS (by omega))
    · refine (sys_iter hS e (k + c)).trans (sup_le ?_ le_sup_right)
      rw [← add_assoc]
      refine (sys_le hS hE hD hc (e + k)).trans (sup_le ?_ ?_)
      · refine (le_sup_left.trans hmap.ge).trans (sup_le le_sup_left (hQ.trans le_sup_right))
      · exact (powSub_anti I E (by omega)).trans le_sup_right
end
end GlobalTheory.CompanionTheory.GE.Comb
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
variable {D : Subobject E}
lemma qc_restrict (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) (hD : QC D) (c e : ℕ) :
    QC (restrictSys I D S c e) :=
  (GlobalTheory.CompanionTheory.GE.supsecs hD _ _ (qc_pullback hE hD (hS.qcoh _)) (qc_pow I hD _)).1
end
end GlobalTheory.CompanionTheory.GE.Comb
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
lemma restrict_succ (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) {D : Subobject E} (hD : QC D)
    {c k : ℕ} (hc : ∀ e, S (e + c) ≤ D ⊔ powSub I E (e + 1))
    (ar : ∀ n, D ⊓ powSub I E (n + k) ≤ (Subobject.map D.arrow).obj (powSub I (D : X.Modules) n))
    (e : ℕ) :
    restrictSys I D S k e = restrictSys I D S k (e + 1) ⊔ powSub I (D : X.Modules) (e + 1) := by
  apply map_inj D
  rw [map_sup', map_restrict, map_restrict]
  have hQ : (Subobject.map D.arrow).obj (powSub I (D : X.Modules) (e + 1 + 1)) ≤
      (Subobject.map D.arrow).obj (powSub I (D : X.Modules) (e + 1)) :=
    (Subobject.map D.arrow).monotone (powSub_succ_le I _ _)
  have hs : e + 1 + k = e + k + 1 := by omega
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    set W := D ⊓ S (e + k + 1) with hW
    have hWq : QC W := qc_inf hE hD (hS.qcoh _)
    have h1 : S (e + k) ≤ W ⊔ powSub I E (e + k + 1) := by
      refine (sys_iter hS (e + k) (1 + c)).trans (sup_le ?_ le_sup_right)
      rw [← add_assoc]
      refine (sys_le hS hE hD hc (e + k + 1)).trans (sup_le le_sup_left ?_)
      exact (powSub_anti I E (by omega)).trans le_sup_right
    have h2 : D ⊓ S (e + k) ≤ (W ⊔ powSub I E (e + k + 1)) ⊓ D :=
      le_inf (inf_le_right.trans h1) inf_le_left
    refine h2.trans ((modular hE hWq (qc_pow I hE _) inf_le_left).trans (sup_le ?_ ?_))
    · rw [hs]
      exact le_sup_left.trans le_sup_left
    · refine le_trans ?_ le_sup_right
      rw [inf_comm, ← hs]
      exact ar (e + 1)
  · rw [hs]
    refine sup_le (sup_le (le_inf inf_le_left ?_ |>.trans le_sup_left) (hQ.trans le_sup_right)) le_sup_right
    exact inf_le_right.trans (sys_anti hS (by omega))
end
end GlobalTheory.CompanionTheory.GE.Comb
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
variable {D : Subobject E}
lemma closedSys_restrict (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) (hD : QC D)
    {c k : ℕ} (hc : ∀ e, S (e + c) ≤ D ⊔ powSub I E (e + 1))
    (ar : ∀ n, D ⊓ powSub I E (n + k) ≤ (Subobject.map D.arrow).obj (powSub I (D : X.Modules) n)) :
    ClosedSys I (D : X.Modules) (restrictSys I D S k) where
  qcoh := qc_restrict hS hE hD k
  pow_le _ := le_sup_right
  succ := restrict_succ hS hE hD hc ar
end
end GlobalTheory.CompanionTheory.GE.Comb
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
lemma eq_top_of_sup_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (J : Ideal R)
    (N : Submodule R M) (h1 : N ⊔ J • ⊤ = ⊤) (m : ℕ) (h2 : J ^ m • (⊤ : Submodule R M) ≤ N) :
    N = ⊤ := by
  have key : ∀ j : ℕ, N ⊔ J ^ j • (⊤ : Submodule R M) = ⊤ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      apply le_antisymm le_top
      calc (⊤ : Submodule R M) = N ⊔ J ^ j • (⊤ : Submodule R M) := ih.symm
        _ ≤ N ⊔ J ^ (j + 1) • (⊤ : Submodule R M) := by
          refine sup_le le_sup_left ?_
          have h3 : J ^ j • (⊤ : Submodule R M) = J ^ j • (N ⊔ J • ⊤) := by rw [h1]
          rw [h3, Submodule.smul_sup, ← Submodule.mul_smul, ← pow_succ]
          exact sup_le (Submodule.smul_le_right.trans le_sup_left) le_sup_right
  exact ((key m).symm.trans (sup_eq_left.2 h2)).symm
end
end GlobalTheory.CompanionTheory.GE.Comb
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
variable {D : Subobject E}
lemma secs_sys_univ (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) {U : X.Opens} (hU : IsAffineOpen U)
    (h0 : secs (S 0) U = Set.univ) (n : ℕ) : secs (S n) U = Set.univ := by
  let J : Ideal Γ(X, U) := Ideal.map (toFunctions (A := A) U) I
  let N : Submodule Γ(X, U) Γ(E, U) :=
    { carrier := secs (S n) U
      add_mem' := fun hx hy => secs_add hx hy
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := fun r _ hx => secs_smul r hx }
  have hp : ∀ m, Ideal.map (toFunctions (A := A) U) (I ^ m) = J ^ m := fun m => Ideal.map_pow _ _ _
  have h1 : N ⊔ J • ⊤ = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ secs (S 0) U := by rw [h0]; trivial
    have hle := sys_iter hS 0 n
    rw [zero_add, zero_add] at hle
    have h2 := secs_mono hle U hx
    rw [(GlobalTheory.CompanionTheory.GE.supsecs hE _ _ (hS.qcoh _) (qc_pow I hE _)).2 U hU, GlobalTheory.CompanionTheory.GE.secs_powSub I E hE _ U hU, hp,
      pow_one] at h2
    obtain ⟨s, hs, t, ht, rfl⟩ := h2
    exact Submodule.add_mem_sup hs ht
  have h2 : J ^ (n + 1) • (⊤ : Submodule Γ(X, U) Γ(E, U)) ≤ N := by
    intro x hx
    have := secs_mono (hS.pow_le n) U
    rw [GlobalTheory.CompanionTheory.GE.secs_powSub I E hE _ U hU, hp] at this
    exact this hx
  have h3 := eq_top_of_sup_smul J N h1 (n + 1) h2
  refine Set.eq_univ_of_forall fun x => ?_
  change x ∈ N
  rw [h3]
  trivial
end
end GlobalTheory.CompanionTheory.GE.Comb
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
variable {D : Subobject E}
lemma propSupp_restrict (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) (hD : QC D)
    (hP : PropSupp A (S 0)) (c : ℕ) : PropSupp A (restrictSys I D S c 0) := by
  obtain ⟨T, hT, hsupp⟩ := hP
  refine ⟨T, hT, supportedIn_of_secs_eq_univ hD (qc_restrict hS hE hD c 0) fun U hU hd => ?_⟩
  have h := secs_sys_univ hS hE hU (secs_eq_univ_of_supportedIn hE (hS.qcoh 0) hsupp hU hd) (0 + c)
  refine Set.eq_univ_of_forall fun x => secs_mono le_sup_left U ?_
  rw [GlobalTheory.CompanionTheory.GE.secs_pullback_arrow]
  change D.arrow.app U x ∈ secs (S (0 + c)) U
  rw [h]
  trivial
end
end GlobalTheory.CompanionTheory.GE.Comb
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
section Affine
variable (F : X.Modules) {V : X.Opens} (hV : IsAffineOpen V)
end Affine
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
section Affine
variable (F : X.Modules) {V : X.Opens} (hV : IsAffineOpen V)
end Affine
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
section Affine
variable (F : X.Modules) {V : X.Opens} (hV : IsAffineOpen V)
end Affine
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
section Affine
variable (F : X.Modules) {V : X.Opens} (hV : IsAffineOpen V)
end Affine
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
section Affine
variable (F : X.Modules) {V : X.Opens} (hV : IsAffineOpen V)
end Affine
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
section Affine
variable (F : X.Modules) {V : X.Opens} (hV : IsAffineOpen V)
end Affine
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
end
end GroundTheory.Arith.SchemeCoh
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.GE.ArtinRees
variable {X : Scheme.{0}} {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
lemma exists_res_eq_of_mem_pow (F : X.Modules) [F.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V)
    (f : Γ(X, V)) (n : ℕ) (y : Γ(F, X.basicOpen f))
    (hy : y ∈ (Ideal.map (toFunctions (A := A) (X.basicOpen f)) (I ^ n) • ⊤ :
      Submodule Γ(X, X.basicOpen f) Γ(F, X.basicOpen f))) :
    ∃ (e : ℕ) (y' : Γ(F, V)),
      y' ∈ (Ideal.map (toFunctions (A := A) V) (I ^ n) • ⊤ : Submodule Γ(X, V) Γ(F, V)) ∧
      resF F (X.basicOpen_le f) y' = resO (X.basicOpen_le f) f ^ e • y := by
  set P : Submodule Γ(X, V) Γ(F, V) := Ideal.map (toFunctions (A := A) V) (I ^ n) • ⊤ with hPdef
  have key : ∀ a ∈ Ideal.map (toFunctions (A := A) (X.basicOpen f)) (I ^ n),
      ∀ z : Γ(F, X.basicOpen f), ∃ (e : ℕ) (y' : Γ(F, V)), y' ∈ P ∧
        resF F (X.basicOpen_le f) y' = resO (X.basicOpen_le f) f ^ e • (a • z) := by
    intro a ha
    rw [← map_toFunctions_res (X.basicOpen_le f)] at ha
    change a ∈ Ideal.span _ at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b, hb, rfl⟩ := ha
      intro z
      obtain ⟨e, z', hz'⟩ := qcoh_exists_res_eq F hV f z
      refine ⟨e, b • z', Submodule.smul_mem_smul hb Submodule.mem_top, ?_⟩
      rw [resF_smul, hz', smul_comm]
    | zero =>
      intro z
      exact ⟨0, 0, P.zero_mem, by simp⟩
    | add a₁ a₂ _ _ h₁ h₂ =>
      intro z
      rw [add_smul]
      exact sat_add F f P _ _ (h₁ z) (h₂ z)
    | smul s a _ h =>
      intro z
      rw [smul_eq_mul, mul_smul, smul_comm s a]
      exact h (s • z)
  refine Submodule.smul_induction_on hy (fun a ha z _ ↦ key a ha z) ?_
  intro y₁ y₂ h₁ h₂
  exact sat_add F f P _ _ h₁ h₂
end GlobalTheory.CompanionTheory.GE.ArtinRees
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.GE.ArtinRees
variable {X : Scheme.{0}}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
lemma resF_mem_pow (F : X.Modules) {U V : X.Opens} (h : V ≤ U) (n : ℕ) (m : Γ(F, U))
    (hm : m ∈ (Ideal.map (toFunctions (A := A) U) (I ^ n) • ⊤ : Submodule Γ(X, U) Γ(F, U))) :
    resF F h m ∈ (Ideal.map (toFunctions (A := A) V) (I ^ n) • ⊤ : Submodule Γ(X, V) Γ(F, V)) := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro a ha z _
    rw [resF_smul]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [← map_toFunctions_res h]
    exact Ideal.mem_map_of_mem _ ha
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy
end GlobalTheory.CompanionTheory.GE.ArtinRees
end
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
end
end GroundTheory.Arith.SchemeCoh
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.GE.ArtinRees
variable {X : Scheme.{0}} {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
theorem local_step {E : X.Modules} [E.IsQuasicoherent] (D : Subobject E)
    [(D : X.Modules).IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V) (k : ℕ)
    (hk : ∀ (n : ℕ) (x : Γ((D : X.Modules), V)), D.arrow.app V x ∈
        (Ideal.map (toFunctions (A := A) V) (I ^ (n + k)) • ⊤ : Submodule Γ(X, V) Γ(E, V)) →
      x ∈ (Ideal.map (toFunctions (A := A) V) (I ^ n) • ⊤ :
        Submodule Γ(X, V) Γ((D : X.Modules), V)))
    (f : Γ(X, V)) (n : ℕ) (x : Γ((D : X.Modules), X.basicOpen f))
    (hx : D.arrow.app _ x ∈ (Ideal.map (toFunctions (A := A) (X.basicOpen f)) (I ^ (n + k)) • ⊤ :
      Submodule Γ(X, X.basicOpen f) Γ(E, X.basicOpen f))) :
    x ∈ (Ideal.map (toFunctions (A := A) (X.basicOpen f)) (I ^ n) • ⊤ :
      Submodule Γ(X, X.basicOpen f) Γ((D : X.Modules), X.basicOpen f)) := by
  set u := resO (X.basicOpen_le f) f with hu
  obtain ⟨e₁, y', hy', hr₁⟩ := exists_res_eq_of_mem_pow I E hV f (n + k) _ hx
  obtain ⟨e₂, d', hd'⟩ := qcoh_exists_res_eq (D : X.Modules) hV f x
  have h0 : resF E (X.basicOpen_le f) (f ^ e₁ • D.arrow.app V d' - f ^ e₂ • y') = 0 := by
    rw [map_sub, resF_smul, resF_smul, resF_app, hd', Scheme.Modules.Hom.app_smul, hr₁, map_pow,
      map_pow, ← hu, smul_smul, smul_smul, mul_comm, sub_self]
  obtain ⟨e₃, he₃⟩ := qcoh_exists_pow_smul_eq_zero E hV f _ h0
  rw [smul_sub, sub_eq_zero] at he₃
  have hmem : D.arrow.app V (f ^ e₃ • f ^ e₁ • d') ∈
      (Ideal.map (toFunctions (A := A) V) (I ^ (n + k)) • ⊤ : Submodule Γ(X, V) Γ(E, V)) := by
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, he₃]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hy')
  have h2 := resF_mem_pow I (D : X.Modules) (X.basicOpen_le f) n _ (hk n _ hmem)
  rw [resF_smul, resF_smul, hd', map_pow, map_pow, ← hu] at h2
  have hU : IsUnit (u ^ e₃ * u ^ e₁ * u ^ e₂) :=
    (((isUnit_resO_basicOpen f).pow e₃).mul ((isUnit_resO_basicOpen f).pow e₁)).mul
      ((isUnit_resO_basicOpen f).pow e₂)
  rw [smul_smul, smul_smul] at h2
  exact (Submodule.smul_mem_iff_of_isUnit _ hU).mp h2
end GlobalTheory.CompanionTheory.GE.ArtinRees
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.GE
open GlobalTheory.CompanionTheory.GE.ArtinRees
theorem artinRees_uniform {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}}
    [X.Over (Spec (.of A))] [IsLocallyNoetherian X] [CompactSpace X] {E : X.Modules}
    (hE : IsCoherent E) (D : Subobject E) (hD : (D : X.Modules).IsQuasicoherent) :
    ∃ k : ℕ, ∀ n : ℕ, D ⊓ powSub I E (n + k) ≤ (Subobject.map D.arrow).obj (powSub I (D : X.Modules) n) := by
  haveI : E.IsQuasicoherent := hE.1
  have hc : ∀ U : X.affineOpens, ∃ k : ℕ, ∀ (n : ℕ) (x : Γ((D : X.Modules), (U : X.Opens))),
      D.arrow.app (U : X.Opens) x ∈ (Ideal.map (toFunctions (A := A) (U : X.Opens)) (I ^ (n + k)) • ⊤ :
        Submodule Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens))) →
      x ∈ (Ideal.map (toFunctions (A := A) (U : X.Opens)) (I ^ n) • ⊤ :
        Submodule Γ(X, (U : X.Opens)) Γ((D : X.Modules), (U : X.Opens))) := fun U ↦ by
    haveI := hE.2 (U : X.Opens) U.2
    haveI := IsLocallyNoetherian.component_noetherian U
    exact exists_const_of_finite I D (U : X.Opens)
  choose c hc using hc
  have hcov : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, ((U : X.Opens) : Set X) := by
    intro x _
    obtain ⟨U, ⟨V, hV, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, hxU⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens ↦ ((U : X.Opens) : Set X)) (fun U ↦ (U : X.Opens).isOpen) hcov
  refine ⟨t.sup c, fun n ↦ ?_⟩
  rw [Subobject.inf_eq_map_pullback]
  refine leOfHom ((Subobject.map D.arrow).map (homOfLE ?_))
  refine le_of_secs_basicOpen _ _ (↑t : Set X.affineOpens) ?_ ?_
  · intro x
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨U, hU, hxU⟩
  · intro U hU f y hy
    rw [secs_pullback_arrow, secs_powSub I E inferInstance _ _ (U.2.basicOpen f)] at hy
    rw [secs_powSub I (D : X.Modules) hD _ _ (U.2.basicOpen f)]
    haveI := hD
    exact local_step I D U.2 (t.sup c)
      (const_mono I D (U : X.Opens) (Finset.le_sup (f := c) hU) (hc U)) f n y hy
end GlobalTheory.CompanionTheory.GE
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.artin_rees_subobject : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsLocallyNoetherian X] [CompactSpace X] {E : X.Modules}, IsCoherent E → ∀ D : Subobject E, (D : X.Modules).IsQuasicoherent → ∃ k : ℕ, ∀ n : ℕ, D ⊓ powSub I E (n + k) ≤ (Subobject.map D.arrow).obj (powSub I (D : X.Modules) n) := by
  first | exact @GlobalTheory.CompanionTheory.GE.artinRees_uniform | exact GlobalTheory.CompanionTheory.GE.artinRees_uniform | (intros; apply GlobalTheory.CompanionTheory.GE.artinRees_uniform <;> assumption)
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
theorem restrict_alg : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsSeparated (X ↘ Spec (.of A))] [LocallyOfFiniteType (X ↘ Spec (.of A))] [QuasiCompact (X ↘ Spec (.of A))] {E : X.Modules}, IsCoherent E → ∀ {S : ℕ → Subobject E}, ClosedSys I E S → PropSupp A (S 0) → ∀ (D : Subobject E), (D : X.Modules).IsQuasicoherent → ∀ c : ℕ, (∀ e, S (e + c) ≤ D ⊔ powSub I E (e + 1)) → ∃ c' : ℕ, ClosedSys I (D : X.Modules) (restrictSys I D S c') ∧ PropSupp A (restrictSys I D S c' 0) ∧ (Alg I (D : X.Modules) (restrictSys I D S c') → PropSupp A D → Alg I E S) := by
  intro A _ _ I X _ _ _ _ E hE S hS hP D hD c hc
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of A))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of A))
  obtain ⟨k, ar⟩ := GlobalTheory.T.artin_rees_subobject I hE D hD
  exact ⟨k, closedSys_restrict hS hE.1 hD hc ar, propSupp_restrict hS hE.1 hD hP k,
    fun halg hPD => alg_of hS hE.1 hD hc (fun T₁ T₂ => GlobalTheory.T.proper_inf_ideal_sheaves _ T₁ T₂) halg hPD⟩
end GlobalTheory.CompanionTheory.GE.Comb
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
theorem solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsSeparated (X ↘ Spec (.of A))] [LocallyOfFiniteType (X ↘ Spec (.of A))] [QuasiCompact (X ↘ Spec (.of A))] {E : X.Modules}, IsCoherent E → ∀ {S : ℕ → Subobject E}, ClosedSys I E S → PropSupp A (S 0) → ∀ (D : Subobject E), (D : X.Modules).IsQuasicoherent → ∀ c : ℕ, (∀ e, S (e + c) ≤ D ⊔ powSub I E (e + 1)) → ∃ c' : ℕ, ClosedSys I (D : X.Modules) (restrictSys I D S c') ∧ PropSupp A (restrictSys I D S c' 0) ∧ (Alg I (D : X.Modules) (restrictSys I D S c') → PropSupp A D → Alg I E S) := by
  first | exact @GlobalTheory.CompanionTheory.GE.Comb.restrict_alg | exact GlobalTheory.CompanionTheory.GE.Comb.restrict_alg | (intros; apply GlobalTheory.CompanionTheory.GE.Comb.restrict_alg <;> assumption)
