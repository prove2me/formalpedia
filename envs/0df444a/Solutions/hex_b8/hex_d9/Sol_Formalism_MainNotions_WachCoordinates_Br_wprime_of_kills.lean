-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.wprime_of_kills
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:24:33.4039+00:00
-- url     : https://prove2.me/submissions/f92794a8-b5a5-4648-8657-a1b6feeba622

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_0e.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankEqOneOfBijective
import Theorems.hex_55.hex_d5.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tr__inv_01620be22490
import Theorems.hex_3e.hex_1d.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tr__mem_N_a3dc02d58b59
import Theorems.hex_14.hex_46.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tr__letter_4ba419c44e00
import Theorems.hex_e1.hex_16.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tr__map_39028789340b
import Theorems.hex_91.hex_27.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_tr__fixed_6994897e7880
import Theorems.hex_c7.hex_a9.Thm_Formalism_MainNotions_WachCoordinates_Br_lp_smul
import Theorems.hex_35.hex_01.Thm_Formalism_MainNotions_WachCoordinates_Br_map_smulO
import Theorems.hex_7d.hex_35.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_C
import Theorems.hex_33.hex_32.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_letter
import Theorems.hex_1d.hex_39.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_surj
import Theorems.hex_5b.hex_ea.Thm_Formalism_MainNotions_WachCoordinates_Br_lc_pow
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_93.hex_cc.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_Coord_t___7391a3013198


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T₁ T₂ : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution {F : LatHom T₁.L T₂.L} {C₁ : Coord W I T₁} {C₂ : Coord W I T₂}
    (h : CoordHom C₁ C₂ F) (hΔ : IsUnit ((W.DelF.card : ℕ) : O)) (c : ZMod n) (r : ℕ)
    (hk : Formalism.MainNotions.LiftingTheory.KillsΔ W F c (Formalism.MainNotions.LiftingTheory.lp W r)) : (latHomOf h).WPrime c r := by
  intro x hx
  obtain ⟨u, hu⟩ := hΔ
  have hxN : C₂.t c x ∈ W.N T₂ := hx
  have hxl : C₂.t c x ∈ W.Nl T₂ c := ⟨C₂.t c x, hxN, C₂.t_letter c x⟩
  obtain ⟨Y, hY, hYx⟩ := hk _ hxl (fun δ hδ => C₂.t_Δ c x δ hδ)
  obtain ⟨Y', hY', rfl⟩ := hY
  have hYN : (letE c : LetA O n) • Y' ∈ W.N T₁ := (W.N T₁).smul_mem _ hY'
  have hYl : (letE c : LetA O n) • ((letE c : LetA O n) • Y') = (letE c : LetA O n) • Y' := by
    rw [smul_smul, letE_mul_self]
  have hmap : W.map F ((letE c : LetA O n) • Y') = (((PD.p : ℕ) : O) ^ r) • C₂.t c x := by
    rw [← lp_smul]
    exact hYx

  obtain ⟨y, hy⟩ := C₁.t_surj c (((u⁻¹ : Oˣ) : O) • trΔ W T₁ ((letE c : LetA O n) • Y'))
    (by rw [smul_comm, trΔ_letter T₁ c _ hYl])
    (fun δ hδ => by rw [map_smul, trΔ_inv T₁ _ δ hδ])
  refine ⟨y, ?_, ?_⟩
  · rw [mem_N, hy, ← algebraMap_smul (LetA O n)]
    exact (W.N T₁).smul_mem _ (trΔ_mem_N T₁ _ hYN)
  · apply C₂.t_inj c
    change C₂.t c (h.f y) = _
    rw [h.coord_hom_map_trace, hy, map_smulO, trΔ_map, hmap, C₂.t_smul, lc_pow, I.d_C, algebraMap_smul,
      trΔ_fixed T₂ _ (fun δ hδ => by rw [map_smul, C₂.t_Δ c x δ hδ]), smul_smul, ← hu,
      Units.inv_mul, one_smul]
end Formalism.MainNotions.WachCoordinates.Br
