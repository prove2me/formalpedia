-- Prove2me | solution 1 for GlobalTheory.HL.RatStab.stab_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:05:52.330732+00:00
-- url     : https://prove2.me/submissions/fd8a9ae3-2e7a-4258-8ef9-469fb9ef8cec

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_7d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCommonStabiliserEqPairingMatrixStabiliser
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianStabiliserRationalUnitriangularPairs
import Theorems.hex_79.hex_3c.Thm_GlobalTheory_HL_RatStab_exists_place
import Theorems.hex_24.hex_ad.Thm_GlobalTheory_HL_RatStab_f_scale
import Theorems.hex_fe.hex_26.Thm_P2M_GlobalTheory_HL_RatStab_f__scale_6105798a684b
import Theorems.hex_ba.hex_9f.Thm_GlobalTheory_HL_RatStab_locM_unitri
import Theorems.hex_4f.hex_5a.Thm_GlobalTheory_HL_RatStab_mat_iff
import Theorems.hex_c8.hex_97.Thm_GlobalTheory_HL_RatStab_loc_of_glob
import Theorems.hex_05.hex_38.Thm_GlobalTheory_HL_RatStab_glob_of_loc
import Theorems.hex_37.hex_be.Thm_GlobalTheory_HL_RatStab_decomp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_19.Thm_GlobalTheory_HL_FrameStab_stab_eq
import Theorems.hex_e9.hex_59.Thm_GlobalTheory_HL_RatExt_rational_extend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.RatStab
open GlobalTheory.HL.FrameStab
namespace GlobalTheory.HL.RatStab
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E} (A : Places F E sig), ∀ (r k : ℕ) (G : GFrames A r k), ∀ s s' : Matrix (Fin (r + 1)) (Fin (r + 1)) E, ((∀ i j, j < i → s i j = 0) ∧ (∀ i, s i i = 1)) → ((∀ i j, j < i → s' i j = 0) ∧ (∀ i, s' i i = 1)) → ((s.map sig).transpose * G.Zh * s' = G.Zh ↔ ∃ h ∈ G.St, (∀ j, h (G.f j) = ∑ i, s i j • G.f i) ∧ ∀ j, h (G.f' j) = ∑ i, s' i j • G.f' i) := by
  intro F E _ _ _ _ _ sig A r k G s s' hs hs'
  constructor
  · intro hz
    have hloc : ∀ p, ∃ h' ∈ (G.S p).St, (∀ j, h' ((G.S p).f j) = ∑ i, locM G p s i j • (G.S p).f i) ∧
        ∀ j, h' ((G.S p).f' j) = ∑ i, locM G p s' i j • (G.S p).f' i := fun p => by
      haveI := (A.loc p).lf
      haveI := (A.loc p).char0
      exact ((stab_eq (A.L p) r k (G.S p)).2 _ _ (locM_unitri G p s hs) (locM_unitri G p s' hs')).1
        ((mat_iff G p s s').2 hz)
    choose hp hpSt hpf hpf' using hloc
    obtain ⟨p0⟩ := exists_place (F := F)
    obtain ⟨hli, hco, -⟩ := decomp G p0
    let t : Fin (r + 1) ⊕ Fin (r + 1) → G.V :=
      Sum.elim (fun j => ∑ i, s i j • G.f i) (fun j => ∑ i, s' i j • G.f' i)
    let φ : G.V →ₗ[E] G.V :=
      LinearMap.ofIsCompl hco ((Module.Basis.span hli).constr E t) (Wc G).subtype
    have hφ1 : ∀ i, φ (gg G i) = t i := by
      intro i
      have h1 := LinearMap.ofIsCompl_apply_left hco (φ := (Module.Basis.span hli).constr E t)
        (ψ := (Wc G).subtype) (Module.Basis.span hli i)
      rw [Module.Basis.constr_basis, Module.Basis.span_apply] at h1
      exact h1
    have hφ2 : ∀ w ∈ Wc G, φ w = w := fun w hw =>
      LinearMap.ofIsCompl_apply_right hco (φ := (Module.Basis.span hli).constr E t)
        (ψ := (Wc G).subtype) ⟨w, hw⟩
    have hspan : Submodule.span E (Set.range (gg G) ∪ (Wc G : Set G.V)) = ⊤ := by
      rw [Submodule.span_union, Submodule.span_eq, hco.sup_eq_top]
    have hExt : ∀ p x, hp p (A.bc p x) = A.bc p (φ x) := by
      intro p
      haveI := (A.loc p).lf
      haveI := (A.loc p).char0
      have heq := LinearMap.ext_on (s := Set.range (gg G) ∪ (Wc G : Set G.V))
        (f := (hp p).toLinearMap.comp (bcL A p _)) (g := (bcL A p _).comp φ) hspan (by
          rintro x (⟨i, rfl⟩ | hx)
          · show hp p (A.bc p (gg G i)) = A.bc p (φ (gg G i))
            rw [hφ1]
            rcases i with j | j
            · exact glob_of_loc G p (G.S p).f G.f (f_scale G p) s (hp p) (hpf p) j
            · exact glob_of_loc G p (G.S p).f' G.f' (f'_scale G p) s' (hp p) (hpf' p) j
          · show hp p (A.bc p x) = A.bc p (φ x)
            rw [hφ2 x hx]
            exact (stab_eq (A.L p) r k (G.S p)).1 (hp p) (hpSt p) _ ((decomp G p).2.2 x hx))
      exact fun x => LinearMap.congr_fun heq x
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 := hExt p0 x
      rw [hx] at h1
      have h2 : A.bc p0 (0 : G.V) = 0 := by funext i; simp [Places.bc]
      rw [h2, LinearEquiv.map_eq_zero_iff] at h1
      exact (RatExt.rational_extend A _ p0).1 (h1.trans h2.symm)
    let h : G.GLV := LinearEquiv.ofBijective φ ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    exact ⟨h, fun p => ⟨hp p, hpSt p, hExt p⟩, fun j => hφ1 (Sum.inl j), fun j => hφ1 (Sum.inr j)⟩
  · rintro ⟨h, hh, h1, h2⟩
    obtain ⟨p⟩ := exists_place (F := F)
    haveI := (A.loc p).lf
    haveI := (A.loc p).char0
    have hh0 : ∀ p, ∃ g' ∈ (G.S p).St, A.Ext p h g' := hh
    obtain ⟨h', hh', hE⟩ := hh0 p
    rw [← mat_iff G p]
    exact ((stab_eq (A.L p) r k (G.S p)).2 _ _ (locM_unitri G p s hs) (locM_unitri G p s' hs')).2
      ⟨h', hh', loc_of_glob G p (G.S p).f G.f (f_scale G p) s h h' hE h1,
        loc_of_glob G p (G.S p).f' G.f' (f'_scale G p) s' h h' hE h2⟩
end GlobalTheory.HL.RatStab
