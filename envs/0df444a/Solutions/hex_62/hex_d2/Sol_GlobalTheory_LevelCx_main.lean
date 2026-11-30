-- Prove2me | solution 1 for GlobalTheory.LevelCx.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:58:13.02345+00:00
-- url     : https://prove2.me/submissions/b0979a97-b033-4054-8527-5f509bc2ed57

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_72.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfTermwiseBiject
import Theorems.hex_6e.hex_dd.Thm_GlobalTheory_LevelCx_zcomp_coe
import Theorems.hex_85.hex_4e.Thm_GlobalTheory_LevelCx_ofHom_coe
import Theorems.hex_6d.hex_43.Thm_GlobalTheory_ColFilt_bijective_of_columns
import Theorems.hex_46.hex_bb.Thm_GlobalTheory_ColFilt_isColumns_terms
import Theorems.hex_19.hex_bf.Thm_GlobalTheory_ColFilt_restr_v
import Theorems.hex_a6.hex_35.Thm_P2M_GlobalTheory_ColFilt__Term_ne_1dd560f21f78
import Theorems.hex_6e.hex_3f.Thm_P2M_GlobalTheory_ColFilt__Term_zero_ec43401aa586
import Theorems.hex_d9.hex_89.Thm_P2M_GlobalTheory_ColFilt_eq_zero_of__Term_556617533bba


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.LevelCx
open GlobalTheory.ColFilt
namespace GlobalTheory.LevelCx
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Cx R) [I.IsStrictlyGE 0], (∀ n, Injective (I.X n)) →
    ∀ {K L : Cx R} [K.IsStrictlyLE 0] [L.IsStrictlyLE 0] (g : K ⟶ L),
    (∀ p n, Function.Bijective (cpull ((CochainComplex.singleFunctor (Shv R) 0).map (g.f p)) I n)) →
    ∀ n, Function.Bijective (cpull g I n) := by
  intro R _ I _ _ K L _ _ g hg
  have hb1 : ∀ p n' m (h : 0 + n' = m), Function.Bijective
      (cpre (Cocycle.ofHom ((CochainComplex.singleFunctor (Shv R) 0).map (g.f p))) I n' m h) := by
    intro p n' m h
    obtain rfl : n' = m := by omega
    exact hg p n'
  let Φ : ∀ n, (∀ _ : Unit, Cochain L I (n - 0)) →+ Cochain K I n := fun n =>
    AddMonoidHom.mk' (fun α => (Cochain.ofHom g).comp (α ()) (by omega))
      (fun α β => Cochain.comp_add _ _ _ _)
  have hΦ0 : ∀ n (α : ∀ _ : Unit, Cochain L I (n - 0)), Φ n α = (Cochain.ofHom g).comp (α ()) (by omega) := fun _ _ => rfl
  have hΦ : ∀ n (α : ∀ _ : Unit, Cochain L I (n - 0)) (t q : ℤ) (hq : t + n = q),
      (Φ n α).v t q hq = g.f t ≫ (α ()).v t q (by omega) := by
    intro n α t q hq
    rw [hΦ0, Cochain.comp_v _ _ _ t t q (add_zero t) (by omega), Cochain.ofHom_v]
  have key : ∀ n' n (h : 0 + n' = n), Function.Bijective (cpre (Cocycle.ofHom g) I n' n h) := by
    intro n' n h
    obtain rfl : n' = n - 0 := by omega
    have := bijective_of_columns (isColumns_terms L) (isColumns_terms K) (fun _ : Unit => I) I (fun _ => 0) Φ
      (fun n m hnm α => by
        rw [hΦ0, hΦ0, δ_comp (Cochain.ofHom g) (α ()) _ 1 (m - 0) m hnm (zero_add 1) (by omega),
          δ_ofHom, Cochain.zero_comp, smul_zero, add_zero])
      (fun p n α hα => by
        show ∀ (c k t : ℤ) (h : c + k = t) (q : ℤ) (hq : t + n = q), p < c → ιTerm K c k t h ≫ (Φ n α).v t q hq = 0
        intro c k t h q hq hc
        by_cases hk : k = 0
        · subst hk
          obtain rfl : c = t := by omega
          have h0 := eq_zero_of_ιTerm (hα () c 0 c h q (by omega) hc)
          rw [hΦ, h0, comp_zero, comp_zero]
        · rw [ιTerm_ne _ _ _ _ _ hk, zero_comp])
      (fun p _ => ⟨fun m x => cpre (Cocycle.ofHom ((CochainComplex.singleFunctor (Shv R) 0).map (g.f p))) I (m - 0) m
          (by omega) (x ()),
        fun m => (hb1 p (m - 0) m (by omega)).comp (Equiv.funUnique Unit _).bijective,
        fun n m h α _ a b ha hb => by
          refine congrArg CohomologyClass.mk (Cocycle.ext (Cochain.ext _ _ fun k q hq => ?_))
          rw [zcomp_coe, ofHom_coe, Cochain.comp_v _ _ _ k k q (add_zero k) (by omega), Cochain.ofHom_v, ha (), hb]
          by_cases hk : k = 0
          · subst hk
            rw [restr_v _ _ p _ _ _ _ 0 p q (add_zero p) _ (by omega), restr_v _ _ p _ _ _ _ 0 p q (add_zero p) _ (by omega),
              hΦ, ιTerm_zero, ιTerm_zero,
              show ((CochainComplex.singleFunctor (Shv R) 0).map (g.f p)).f 0 =
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (K.X p)).hom ≫ g.f p ≫
                  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (L.X p)).inv from
                HomologicalComplex.single_map_f_self _ _ _]
            exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))))
          · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (K.X p) k hk).eq_of_src _ _⟩)
      n (fun x => cpre (Cocycle.ofHom g) I (n - 0) n h (x ()))
      (fun a b hb => congrArg CohomologyClass.mk (Cocycle.ext (by rw [zcomp_coe, hb]; rfl)))
    exact this.comp (Equiv.funUnique Unit _).symm.bijective
  intro n
  exact key n n (zero_add n)
end GlobalTheory.LevelCx
