-- Prove2me | solution 1 for Formalism.L2.DIV.pb_dual_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:05.496388+00:00
-- url     : https://prove2.me/submissions/5b0e3027-9dbc-42eb-b10b-bd0495324f2a

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Theorems.hex_ba.hex_83.Thm_Formalism_L2_DIV_pb_common_den
import Theorems.hex_a5.hex_a7.Thm_Formalism_L2_DIV_pb_isBasisAt_dualFr
import Theorems.hex_14.hex_ff.Thm_Formalism_L2_DIV_pb_pairB_osmul_left
import Theorems.hex_f3.hex_e8.Thm_Formalism_L2_DIV_pb_pairB_osmul_right
import Theorems.hex_7a.hex_0b.Thm_Formalism_L2_DIV_pb_pairB_osmul
import Theorems.hex_c7.hex_da.Thm_Formalism_L2_DIV_pb_osmul_mem_VV
import Theorems.hex_27.hex_28.Thm_Formalism_L2_DIV_pb_pairB_frames
import Theorems.hex_8a.hex_e7.Thm_Formalism_L2_DIV_latticeBasisExists_holds
import Theorems.hex_41.hex_ab.Thm_Formalism_L2_DIV_lc_iInf_locP
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP
import Theorems.hex_98.hex_a2.Thm_Formalism_L2_DIV_lc_mem_locP
import Theorems.hex_5b.hex_97.Thm_Formalism_L2_DIV_lc_mul_notMem
import Theorems.hex_8e.hex_99.Thm_Formalism_L2_DIV_nb_mem_locP
import Theorems.hex_71.hex_78.Thm_Formalism_L2_DIV_nb_mem_transLat
import Theorems.hex_77.hex_4b.Thm_Formalism_L2_DIV_polyAction_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b9.hex_d6.Thm_P2M_Formalism_L2_DIV_polyAction_one__f4d3cf3e4198


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (lam : ι → DomWeight n) (T T' : Submodule (𝓞 K) (Pol K ι n))
    (hTV : ∀ x ∈ T, x ∈ VV K lam) (hTV' : ∀ x ∈ T', x ∈ VV K lam)
    (hdual : ∀ x ∈ VV K lam, (x ∈ T ↔ ∀ y ∈ T', pairB lam x y ∈ (1 : Submodule (𝓞 K) K)))
    (hfg : T'.FG)
    (hInd : ∀ (w : HeightOneSpectrum (𝓞 K)) (M : ι → Submodule (𝓞 K) (Fin n → K)) (B B' : ι → GL (Fin n) K),
      (∀ τ, IsBasisAt w (M τ) (B τ)) → (∀ τ, IsBasisAt w (M τ) (B' τ)) → ∀ F : Pol K ι n,
      (actP lam B⁻¹ F ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T ↔ actP lam B'⁻¹ F ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T))
    (hLoc : ∀ (M : ι → Submodule (𝓞 K) (Fin n → K)), (∀ τ, Submodule.IsLattice K (M τ)) →
      ∀ (w : HeightOneSpectrum (𝓞 K)) (B : ι → GL (Fin n) K), (∀ τ, IsBasisAt w (M τ) (B τ)) →
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (transLat lam T' M) =
        (Formalism.HermitianLatticesTheory.localization₂ w.asIdeal T').map ((actP lam B).restrictScalars (𝓞 K)))
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) (x : Pol K ι n)
    (hx : x ∈ VV K lam) :
    x ∈ transLat lam T (fun τ => dualFr (M τ)) ↔
      ∀ y ∈ transLat lam T' M, y ∈ VV K lam → pairB lam x y ∈ (1 : Submodule (𝓞 K) K) := by
  constructor
  · intro hxT y hy _
    rw [← lc_iInf_locP (1 : Submodule (𝓞 K) K), Submodule.mem_iInf]
    intro w
    choose B hB using fun τ => latticeBasisExists_holds K n (M τ) (hM τ) w
    have hBd : ∀ τ, IsBasisAt w (dualFr (M τ)) (invTrK B τ) :=
      fun τ => pb_isBasisAt_dualFr w _ (hM τ).fg _ (hB τ)
    obtain ⟨s, hs, hsx⟩ := (nb_mem_locP w _ _).1 ((nb_mem_transLat lam T _ x).1 hxT w _ hBd)
    obtain ⟨t, ht, hty⟩ := (nb_mem_locP w _ _).1 ((nb_mem_transLat lam T' _ y).1 hy w _ hB)
    have h := (hdual _ (hTV _ hsx)).1 hsx _ hty
    rw [pb_pairB_osmul, pb_pairB_frames] at h
    exact (lc_mem_locP w _ _).2 ⟨s * t, lc_mul_notMem w hs ht, h⟩
  · intro h
    rw [nb_mem_transLat]
    intro w B' hB'
    choose B hB using fun τ => latticeBasisExists_holds K n (M τ) (hM τ) w
    have hBd : ∀ τ, IsBasisAt w (dualFr (M τ)) (invTrK B τ) :=
      fun τ => pb_isBasisAt_dualFr w _ (hM τ).fg _ (hB τ)
    rw [hInd w _ B' (invTrK B) hB' hBd]
    have hx0V : actP lam (invTrK B)⁻¹ x ∈ VV K lam := polyAction_mem_VV lam _ hx
    have h1 : ∀ y0 ∈ T', pairB lam (actP lam (invTrK B)⁻¹ x) y0 ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K) := by
      intro y0 hy0
      have h2 : actP lam B y0 ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (transLat lam T' M) := by
        rw [hLoc M hM w B hB]
        exact ⟨y0, lc_le_locP w _ hy0, rfl⟩
      obtain ⟨t, ht, hty⟩ := (nb_mem_locP w _ _).1 h2
      have h3 := h _ hty (pb_osmul_mem_VV lam t (polyAction_mem_VV lam B (hTV' _ hy0)))
      rw [pb_pairB_osmul_right, ← pb_pairB_frames lam B, ← polyAction_mul, inv_mul_cancel, polyAction_one₂] at h3
      exact (lc_mem_locP w _ _).2 ⟨t, ht, h3⟩
    obtain ⟨S, hS⟩ := hfg
    obtain ⟨s, hs, hsS⟩ := pb_common_den w (1 : Submodule (𝓞 K) K) S
      (fun y0 => pairB lam (actP lam (invTrK B)⁻¹ x) y0) fun y0 hy0 => h1 y0 (hS ▸ Submodule.subset_span hy0)
    refine (nb_mem_locP w _ _).2 ⟨s, hs, ?_⟩
    rw [hdual _ (pb_osmul_mem_VV lam s hx0V)]
    intro y hy
    rw [← hS] at hy
    rw [pb_pairB_osmul_left]
    induction hy using Submodule.span_induction with
    | mem y hy => exact hsS y hy
    | zero => rw [map_zero, smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add, smul_add]; exact add_mem ha hb
    | smul c a _ ha =>
      show s • pairB lam (actP lam (invTrK B)⁻¹ x) (c • a) ∈ (1 : Submodule (𝓞 K) K)
      rw [pb_pairB_osmul_right, smul_comm]
      exact Submodule.smul_mem _ c ha
end Formalism.L2.DIV
