-- Prove2me | solution 1 for Formalism.MainNotions.N.K.selmer_length_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:46:01.228031+00:00
-- url     : https://prove2.me/submissions/8e4dda21-59d7-47ba-b841-3969bcee11a6

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Theorems.hex_8d.hex_a6.Thm_Formalism_MainNotions_N_K_qU_mono
import Theorems.hex_56.hex_a8.Thm_Formalism_MainNotions_N_K_inequality_of_finite_terms
import Theorems.hex_90.hex_0a.Thm_Formalism_MainNotions_N_K_eON_eq
import Theorems.hex_f8.hex_69.Thm_Formalism_MainNotions_N_K_row_mem_plSet
import Theorems.hex_fa.hex_e3.Thm_Formalism_MainNotions_N_K_col_mem_plSet
import Theorems.hex_91.hex_9d.Thm_Formalism_MainNotions_N_K_q_mem_plSet
import Theorems.hex_b3.hex_2f.Thm_Formalism_MainNotions_N_K_sum_rowsN
import Theorems.hex_6e.hex_f2.Thm_Formalism_MainNotions_N_K_sum_qsN
import Theorems.hex_3f.hex_3b.Thm_Formalism_MainNotions_N_K_sum_cols
import Theorems.hex_dd.hex_83.Thm_Formalism_MainNotions_N_K_card_cols
import Theorems.hex_95.hex_b5.Thm_Formalism_MainNotions_N_K_cols_eq
import Theorems.hex_e9.hex_91.Thm_Formalism_MainNotions_N_K_plOf_mem_col
import Theorems.hex_d8.hex_3d.Thm_Formalism_MainNotions_N_K_invariants_length_sup_ne_top
import Theorems.hex_f3.hex_cc.Thm_Formalism_MainNotions_N_K_qU_H0N_le
import Theorems.hex_74.hex_c8.Thm_Formalism_MainNotions_N_K_vcc_eq_qU
import Theorems.hex_19.hex_41.Thm_Formalism_MainNotions_N_K_sPi_eq_qU
import Theorems.hex_b1.hex_74.Thm_Formalism_MainNotions_N_K_twist_invariants_unit_change
import Theorems.hex_25.hex_3b.Thm_Formalism_MainNotions_N_K_qU_ShaN
import Theorems.hex_90.hex_be.Thm_Formalism_MainNotions_N_K_lenUnit_zeta
import Theorems.hex_af.hex_07.Thm_Formalism_MainNotions_N_K_zeta_ne_top
import Theorems.hex_9a.hex_f1.Thm_Formalism_MainNotions_N_K_qU_vdel
import Theorems.hex_78.hex_9d.Thm_Formalism_MainNotions_N_K_plOf_idx
import Theorems.hex_a6.hex_3e.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_h0W
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.N.K
theorem _root_.solution (lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ) (e' : HeightOneSpectrum (𝓞 D.host.E) → ℕ)
    (cB : ℕ) (rowLen h0d : ℕ → ℕ∞) (vδ : ℕ∞) (Nn : ℕ)
    (hvδ : vδ = eON i * ((∑ k ∈ Finset.Ioo 0 D.R.t, (D.nd.s0 i + padicValNat (D.nd.l i) k) : ℕ) : ℕ∞))
    (hN : Nn = D.R.r)
    (hd : Module.length (D.nd.O i) (D.nd.O i ⧸ ccAt (D.nd.T i) (D.nd.Z i) π) ≤
      ∑ w ∈ rowsN i dc, rowLen w +
        ∑ w ∈ Finset.univ.image (colIdx i dc), (eON i * (e'N i dc e' w : ℕ∞) +
          (jN i ρ π dc w : ℕ∞) * (eON i * (e'N i dc e' w : ℕ∞) + vδ) + 2 * vδ + h0d w) + sN i ρ π +
        ∑ e ∈ Finset.Ioo 0 D.R.t, ShaN i e +
        eON i * (padicValNat (D.nd.l i) (classNumber D.host.E) : ℕ∞) +
        (D.R.t : ℕ∞) * eON i * (cB : ℕ∞) * ∑ w ∈ rowsN i dc, ((ReciprocityTheory.Gal.locDeg (plOf i dc w) : ℕ∞) + 2) +
        4 * ((Nn : ℕ∞) + D.R.t) * (((Finset.univ.image (colIdx i dc)).card : ℕ∞) + 1) * vδ +
        (D.R.t : ℕ∞) * ((Finset.univ.image (colIdx i dc)).card : ℕ∞) * invariantsLengthSup i dc +
        (D.R.t : ℕ∞) * ∑ w ∈ qsN i dc, IsDiscreteValuationRing.addVal (D.nd.O i) (zetaN i dc w - 1))
    (hT4 : TieRow i dc rowLen lenRow) (hT3 : LeTwistInvariantsAtColumns i ρ π dc h0d) (hF1 : FiniteTwistInvariants i ρ π dc)
    (hF2 : FiniteCharacterInvariants i dc) (hz : ZetaNe i) (hs : Br.sFin D.loc D.nbr i ρ π)
    (hsha : ∀ e ∈ Finset.Ioo 0 D.R.t, Formalism.GaloisCohomology.shaLen (D.nd.ldat (D.nd.l i)) (e : ℤ) < ⊤) :
    D.nd.vcc i π ≤
      (∑ w ∈ dc.row ∪ dc.col, TruncatedSeriesCountingIdentities.lenW i ρ π dc lenRow e' w) + Br.sPi D.loc D.nbr i ρ π +
      (∑ e ∈ Finset.Ioo 0 D.R.t, D.what₂.shaLen (D.nd.l i) e) +
      (padicValNat (D.nd.l i) (Formalism.MainNotions.N.hE D.host) : ℚ) +
      (D.R.t : ℚ) * (∑ w ∈ dc.row, ((Formalism.MainNotions.N.locDeg D.host.E w : ℚ) + 2) * (cB : ℚ)) +
      4 * (D.R.nV : ℚ) * ((dc.col.card : ℚ) + 1) * D.nd.vdel i +
      (D.R.t : ℚ) * (dc.col.card : ℚ) * h0 D.nd i dc.col +
      (D.R.t : ℚ) * (∑ v ∈ D.nd.Q i, lenUnit (O := D.nd.O i) (D.nd.l i)
        (D.nd.O i ⧸ Ideal.span {D.nd.zeta i v - 1})) := by
  obtain ⟨e, he0, he⟩ := eON_eq i
  have hEt : (eON i).toNat = e := by rw [he, ENat.toNat_natCast]
  have hEpos : (0 : ℚ) < ((eON i).toNat : ℚ) := by rw [hEt]; exact_mod_cast Nat.pos_of_ne_zero he0

  have hR : ∀ w ∈ rowsN i dc, rowLen w ≠ ⊤ := fun w hw => (hT4 w hw).1
  have hH : ∀ w ∈ Finset.univ.image (colIdx i dc), h0d w ≠ ⊤ := by
    intro n hn
    rw [cols_eq] at hn
    exact ne_top_of_le_ne_top (hF1 _ (plOf_mem_col i dc hn)).ne (hT3 n hn)
  have hv : vδ ≠ ⊤ := by rw [hvδ, he, ← Nat.cast_mul]; exact ENat.natCast_ne_top _
  have hs' : sN i ρ π ≠ ⊤ := (show sN i ρ π < ⊤ from hs).ne
  have hSha : ∀ k ∈ Finset.Ioo 0 D.R.t, ShaN i k ≠ ⊤ := by
    intro k hk
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (hsha k hk).ne
    unfold ShaN
    rw [← hm, he, ← Nat.cast_mul]
    exact ENat.natCast_ne_top _
  have hz' : ∀ n ∈ qsN i dc, IsDiscreteValuationRing.addVal (D.nd.O i) (zetaN i dc n - 1) ≠ ⊤ := by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
    unfold zetaN
    rw [plOf_idx i dc (q_mem_plSet i dc hv)]
    exact zeta_ne_top i hz hv
  have key := inequality_of_finite_terms e he0 (eON i) he _ (rowsN i dc) (Finset.univ.image (colIdx i dc)) (qsN i dc) rowLen h0d
    (fun w => IsDiscreteValuationRing.addVal (D.nd.O i) (zetaN i dc w - 1)) (e'N i dc e') (jN i ρ π dc)
    (fun w => ReciprocityTheory.Gal.locDeg (plOf i dc w)) vδ (sN i ρ π) (invariantsLengthSup i dc) (ShaN i)
    (padicValNat (D.nd.l i) (classNumber D.host.E)) D.R.t cB Nn hR hH hv hs' hSha (invariants_length_sup_ne_top i dc hF2) hz' hd
  rw [← hEt] at key
  rw [vcc_eq_qU]

  have hvd := qU_vdel i hvδ
  have A0 : ∑ w ∈ dc.row ∪ dc.col, TruncatedSeriesCountingIdentities.lenW i ρ π dc lenRow e' w =
      ∑ w ∈ dc.row, lenRow w + ∑ w ∈ dc.col, TruncatedSeriesCountingIdentities.lenW i ρ π dc lenRow e' w := by
    rw [Finset.sum_union dc.disj]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    unfold TruncatedSeriesCountingIdentities.lenW
    rw [dif_neg (Finset.disjoint_left.mp dc.disj hw)]
  have A1 : ∑ n ∈ rowsN i dc, qU (eON i).toNat (rowLen n) ≤ ∑ w ∈ dc.row, lenRow w := by
    rw [sum_rowsN]
    refine Finset.sum_le_sum fun v hv => ?_
    have hn : idx i dc v ∈ rowsN i dc := Finset.mem_image_of_mem _ hv
    have h2 := (hT4 _ hn).2
    rw [plOf_idx i dc (row_mem_plSet i dc hv)] at h2
    unfold qU
    rw [div_le_iff₀ hEpos]
    linarith
  have A2 : ∑ w ∈ Finset.univ.image (colIdx i dc),
      ((e'N i dc e' w : ℚ) + (jN i ρ π dc w : ℚ) * ((e'N i dc e' w : ℚ) + qU (eON i).toNat vδ) +
        2 * qU (eON i).toNat vδ + qU (eON i).toNat (h0d w)) ≤
      ∑ w ∈ dc.col, TruncatedSeriesCountingIdentities.lenW i ρ π dc lenRow e' w := by
    rw [sum_cols]
    refine Finset.sum_le_sum fun v hv => ?_
    have hpo := plOf_idx i dc (col_mem_plSet i dc hv)
    have hw : v ∈ placesOver D.host.E (D.nd.l i) := (dc.cover v).1 (Or.inr hv)
    have hjw : ∀ u (hu : u = v) (h : u ∈ placesOver D.host.E (D.nd.l i)),
        Br.jW D.loc D.nbr i u h ρ π = Br.jW D.loc D.nbr i v hw ρ π := by
      rintro u rfl h; rfl
    have hj : jN i ρ π dc (idx i dc v) = Br.jW D.loc D.nbr i v hw ρ π := by
      unfold jN
      rw [dif_pos (by rw [hpo]; exact hw)]
      exact hjw _ hpo _
    have he' : e'N i dc e' (idx i dc v) = e' v := by unfold e'N; rw [hpo]
    have hn : idx i dc v ∈ colsN i dc := Finset.mem_image_of_mem _ hv
    have hh : qU (eON i).toNat (h0d (idx i dc v)) ≤ Br.h0W i v ρ π := by
      rw [twist_invariants_unit_change]
      have h3 := hT3 _ hn
      rw [hpo] at h3
      exact qU_mono h3 (hF1 v hv).ne
    unfold TruncatedSeriesCountingIdentities.lenW
    rw [dif_pos hv]
    unfold Br.lenCol
    rw [hj, he', hvd]
    linarith
  have A3 : qU (eON i).toNat (sN i ρ π) = Br.sPi D.loc D.nbr i ρ π := (sPi_eq_qU i ρ π).symm
  have A4 : ∑ k ∈ Finset.Ioo 0 D.R.t, qU (eON i).toNat (ShaN i k) =
      ∑ k ∈ Finset.Ioo 0 D.R.t, D.what₂.shaLen (D.nd.l i) k :=
    Finset.sum_congr rfl fun k hk => qU_ShaN i hk (hsha k hk)
  have A5 : ((padicValNat (D.nd.l i) (classNumber D.host.E) : ℕ) : ℚ) =
      (padicValNat (D.nd.l i) (Formalism.MainNotions.N.hE D.host) : ℚ) := rfl
  have A6 : ∑ n ∈ rowsN i dc, ((ReciprocityTheory.Gal.locDeg (plOf i dc n) : ℚ) + 2) * (cB : ℚ) =
      ∑ w ∈ dc.row, ((Formalism.MainNotions.N.locDeg D.host.E w : ℚ) + 2) * (cB : ℚ) := by
    rw [sum_rowsN]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [plOf_idx i dc (row_mem_plSet i dc hv)]
    rfl
  have A7 : 4 * ((Nn : ℚ) + D.R.t) * (((Finset.univ.image (colIdx i dc)).card : ℕ) + 1 : ℚ) *
      qU (eON i).toNat vδ = 4 * (D.R.nV : ℚ) * ((dc.col.card : ℚ) + 1) * D.nd.vdel i := by
    rw [card_cols, hvd, hN]
    unfold Ranks.nV
    push_cast
    ring
  have A8 : (D.R.t : ℚ) * (((Finset.univ.image (colIdx i dc)).card : ℕ) : ℚ) * qU (eON i).toNat (invariantsLengthSup i dc) ≤
      (D.R.t : ℚ) * (dc.col.card : ℚ) * h0 D.nd i dc.col := by
    rw [card_cols]
    exact mul_le_mul_of_nonneg_left (qU_H0N_le i dc) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have A9 : ∑ n ∈ qsN i dc, qU (eON i).toNat (IsDiscreteValuationRing.addVal (D.nd.O i) (zetaN i dc n - 1)) =
      ∑ v ∈ D.nd.Q i, lenUnit (O := D.nd.O i) (D.nd.l i) (D.nd.O i ⧸ Ideal.span {D.nd.zeta i v - 1}) := by
    rw [sum_qsN]
    refine Finset.sum_congr rfl fun v hv => ?_
    unfold zetaN
    rw [plOf_idx i dc (q_mem_plSet i dc hv), lenUnit_zeta]
  rw [A3, A4, A5, A6, A7, A9] at key
  rw [A0]
  linarith
end Formalism.MainNotions.N.K
