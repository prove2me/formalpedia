-- Prove2me | solution 1 for GlobalTheory.T.langlands_rep_ordered_word_occurs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:58:58.228711+00:00
-- url     : https://prove2.me/submissions/d8aa729e-6f8b-4bd2-b939-feb24e273537

import Mathlib
import Definitions.hex_3a.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsRepOrderedWordOccurs
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_0e.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsRepOrderedWordOccursStatement
import Theorems.hex_60.hex_34.Thm_GlobalTheory_CompanionTheory_FrobJm_one_le_jm
import Theorems.hex_dc.hex_da.Thm_GlobalTheory_CompanionTheory_ZWordL_decW_eq_decWord
import Theorems.hex_30.hex_3c.Thm_GlobalTheory_CompanionTheory_ZWordL_isCusp_of_mem_decWord
import Theorems.hex_82.hex_13.Thm_GlobalTheory_CompanionTheory_ZWordL_nontrivial_of_isIrreducible
import Theorems.hex_dc.hex_58.Thm_GlobalTheory_CompanionTheory_ZWordL_sum_get_decWord
import Theorems.hex_9e.hex_93.Thm_GlobalTheory_LocGL_IsCosocle_isSubquotient
import Theorems.hex_a1.hex_d7.Thm_GlobalTheory_LocGL_SumProd_deg_of_isL
import Theorems.hex_3d.hex_21.Thm_GlobalTheory_LocGL_SumProd_exists_isLSeg_of_isL
import Theorems.hex_85.hex_8a.Thm_GlobalTheory_LocGL_SumProd_sum_fst_of_lFactors
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_3a.hex_01.Thm_GlobalTheory_T_jacquet_multiplicity_transitive_le
import Theorems.hex_11.hex_86.Thm_GlobalTheory_T_segment_rep_jacquet_word_multiplicity
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.SmGL.Segment
open GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem sum_term_fst (Δ : Segment k) : ∑ a, (Δ.term a).1 = Δ.deg := by
  show ∑ _a : Fin Δ.len, Δ.d = Δ.len * Δ.d
  simp
end GlobalTheory.SmGL.Segment
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N h : ℕ}
section Equiv
variable {π : Representation ℂ (GL (Fin N) k) V} {σ : Representation ℂ (GL (Fin N) k) W} {Δ : Segment k}
  {𝔪 : Multiset (Segment k)}
theorem IsLSeg.deg_eq (h : IsLSeg Δ π) : Δ.deg = N := by
  obtain ⟨hd, -⟩ := h
  exact Δ.sum_term_fst.symm.trans hd
end Equiv
end GlobalTheory.LocGL
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
namespace GlobalTheory
namespace SmGL
section Transport
variable {F G H V : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
end Transport
end SmGL
end GlobalTheory
end
end
section
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
namespace GlobalTheory
namespace SmGL
section Transport
variable {F G H V : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
end Transport
end SmGL
end GlobalTheory
end
end
section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
noncomputable section
namespace GlobalTheory.CompanionTheory.ZWordL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem wd_wtW_of_isL : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL), LSocleGL k → LSegJacquet k → ∀ (𝔪 : Multiset (Segment k)) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsL 𝔪 π → ∀ (h : ℕ) (Δ : Fin h → Segment k), IsOrderedForm Δ 𝔪 → Wd π (wtW Δ) := by
  intro k _ _ _ _ hA hS hJ 𝔪 N V _ _ π hπ h Δ hΔ
  have hmem : ∀ i, Δ i ∈ 𝔪 := fun i => hΔ.1 ▸ Multiset.mem_map_of_mem Δ (Finset.mem_univ i)
  choose x hx using fun i => SumProd.exists_isLSeg_of_isL hπ (hmem i)
  have hF : LFactors 𝔪 x := ⟨Δ, hΔ, hx⟩
  have hd0 : ∑ a, (x a).1 = N := (SumProd.sum_fst_of_lFactors hF).trans (SumProd.deg_of_isL hπ)
  have hd : ∑ a, (x (Fin.rev a)).1 = N := (Equiv.sum_comp Fin.revPerm (fun a => (x a).1)).trans hd0
  obtain ⟨hirr, f, hfinj, -⟩ := hS 𝔪 h N x hd hF π hπ
  obtain ⟨h', x', hd', hF', hcos⟩ := hπ
  have hsm : IsSmooth π := IsSubquotient.isSmooth (IsCosocle.isSubquotient hcos) (isSmooth_prodIrr _ _)
  have hfl : HasFiniteLength π := hasFiniteLength_of_isIrreducible hirr
  haveI := nontrivial_of_isIrreducible hirr
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 : 1 ≤ jm (x ∘ Fin.rev) hd π :=
    GlobalTheory.CompanionTheory.FrobJm.one_le_jm hA (x ∘ Fin.rev) hd π hsm f
      ⟨v, fun h0 => hv (hfinj (h0.trans (map_zero f).symm))⟩
  have hW : ∀ b, ∑ a, ((Cos.decWord (Δ (Fin.rev b))).get a).1 = ((x ∘ Fin.rev) b).1 := fun b =>
    (sum_get_decWord _).trans (hx (Fin.rev b)).deg_eq
  have h2 := GlobalTheory.T.jacquet_multiplicity_transitive_le hA (x ∘ Fin.rev) hd (fun b => Cos.decWord (Δ (Fin.rev b))) π hsm hfl hW
  have h3 : ∀ b, Cos.jmL (Cos.decWord (Δ (Fin.rev b))) ((x ∘ Fin.rev) b).rep = 1 := fun b =>
    (GlobalTheory.T.segment_rep_jacquet_word_multiplicity hA hJ (Δ (Fin.rev b)) _ (hx (Fin.rev b)) _ (isCusp_of_mem_decWord _)).1 rfl
  rw [Finset.prod_congr rfl (fun b _ => h3 b), Finset.prod_const_one, mul_one] at h2
  have h4 := h1.trans h2
  have hw : (List.ofFn fun b => Cos.decWord (Δ (Fin.rev b))).flatten = wtW Δ := by
    simp only [wtW, decW_eq_decWord]
  rw [hw] at h4
  unfold Cos.jmL at h4
  split_ifs at h4 with hdw
  · exact ⟨hdw, fun h0 => by rw [h0] at h4; simp at h4⟩
  · simp at h4
end GlobalTheory.CompanionTheory.ZWordL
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
set_option maxHeartbeats 1000000
theorem solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL), LSocleGL k → LSegJacquet k → ∀ (𝔪 : Multiset (Segment k)) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsL 𝔪 π → ∀ (h : ℕ) (Δ : Fin h → Segment k), IsOrderedForm Δ 𝔪 → Wd π (wtW Δ) := by
  first | exact @GlobalTheory.CompanionTheory.ZWordL.wd_wtW_of_isL | exact GlobalTheory.CompanionTheory.ZWordL.wd_wtW_of_isL | (intros; apply GlobalTheory.CompanionTheory.ZWordL.wd_wtW_of_isL <;> assumption)
