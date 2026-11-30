-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.rho_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:17.373111+00:00
-- url     : https://prove2.me/submissions/7de0f04e-ed4e-4b27-9cdf-24689e9bc05f

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Theorems.hex_39.hex_a0.Thm_Formalism_MainNotions_WachCoordinates_Br_relay_N
import Theorems.hex_eb.hex_a8.Thm_Formalism_MainNotions_WachCoordinates_Br_isPs_d
import Theorems.hex_ca.hex_08.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_d_smul_N__b323dea22781
import Theorems.hex_3a.hex_96.Thm_Formalism_MainNotions_WachCoordinates_Br_tot_single
import Theorems.hex_21.hex_58.Thm_Formalism_MainNotions_WachCoordinates_Br_tot_sm
import Theorems.hex_7f.hex_91.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_q
import Theorems.hex_33.hex_32.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_letter
import Theorems.hex_ba.hex_1e.Thm_Formalism_MainNotions_WachCoordinates_Br_cocycle_iff
import Theorems.hex_6c.hex_6f.Thm_Formalism_MainNotions_WachCoordinates_Br_mem_Zf
import Theorems.hex_93.hex_cc.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_Coord_t___7391a3013198
import Theorems.hex_73.hex_32.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_mem_Z1D__480100e2035b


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
    {I : BaseId W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution (hF1 : F1 W) (hF2 : F2 W) (hcr : IsCrys PD T.ρ) (hh M : ℕ)
    (hJ : ∀ τ : K →ₐ[Qp] LL, JumpsInV PD T.ρ τ (Set.Icc (-(hh : ℤ)) hh))
    (hM : hh < (PD.p - 1) * M) (C : Coord W I T) (h5 : ∀ i, (latOf C).P5M i hh)
    (c c' : ZMod n) (k : ℕ) (hc : c' + (k : ZMod n) = c) (Λ : PowerSeries O) (hΛ : Λ ∈ PsM I.Bs)
    (w : C.V) (hw : w ∈ Formalism.ExponentWindows.E.dv Λ ((latOf C).pull c' k)) (j g sig : ℕ) (y z : ZMod n → C.V)
    (hρ : (latOf C).IsRho c j M g sig w y z) : (y, z) ∈ Zf C := by
  obtain ⟨τ, ⟨hτ, -⟩, hy, hcoc, hz⟩ := hρ
  have hZ : (tot C y, tot C z) ∈ W.wachCocyclesDelta T := (cocycle_iff C y z).1 hcoc
  have hzM := tot_sm C M z hz
  have hyt : tot C y = C.t (c + (j : ZMod n)) (I.Bs.lc ^ sig • (latOf C).phiIt c j w - τ) := by
    rw [hy, tot_single]
  refine (mem_Zf C _).2 ⟨⟨_, hZ⟩, ?_, rfl⟩
  refine hF2 hh M hM T hcr hJ (c + (j : ZMod n)) ⟨_, hZ⟩ ⟨?_, ?_, hzM⟩ ?_
  · change (letE (c + (j : ZMod n)) : LetA O n) • tot C y = tot C y
    rw [hyt]
    exact C.t_letter _ _
  · change W.γD T W.gamK (tot C y) - tot C y ∈ mulSet W T (W.π₀ ^ M) (W.NΔ T)
    rw [((mem_Z1DΔ _ _).1 hZ).1]
    obtain ⟨x, hx, hxz⟩ := hzM
    obtain ⟨x', hx', hφ⟩ := ((hF1 hh M hM).1 T hcr hJ).1 x hx
    refine ⟨I.d I.Bs.q • x' - x, (W.NΔ T).sub_mem (d_smul_NΔ _ hx') hx, ?_⟩
    rw [hxz, hφ, smul_sub, I.d_q, mul_smul]
  · obtain ⟨Pr, hPr, hN⟩ := relay_N (latOf C) hh h5 c c' k j hc Λ hΛ (I.Bs.lc ^ sig) w τ hw hτ
    refine ⟨I.d Pr, isPs_d hPr, ?_⟩
    change I.d Pr • tot C y ∈ W.NΔ T
    rw [hyt, ← C.t_smul]
    exact ⟨hN, fun δ hδ => C.t_Δ _ _ δ hδ⟩
end Formalism.MainNotions.WachCoordinates.Br
