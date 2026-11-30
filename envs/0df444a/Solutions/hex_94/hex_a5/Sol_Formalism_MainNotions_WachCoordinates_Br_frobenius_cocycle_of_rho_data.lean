-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.frobenius_cocycle_of_rho_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:40:22.37216+00:00
-- url     : https://prove2.me/submissions/f02896b9-b5db-40dc-817d-4592d62e48cd

import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_2b.hex_4e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusCocycleOfRhoData
import Theorems.hex_7f.hex_91.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_q
import Theorems.hex_33.hex_32.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_letter
import Theorems.hex_3a.hex_96.Thm_Formalism_MainNotions_WachCoordinates_Br_tot_single
import Theorems.hex_21.hex_58.Thm_Formalism_MainNotions_WachCoordinates_Br_tot_sm
import Theorems.hex_ca.hex_08.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_d_smul_N__b323dea22781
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
    {I : BaseId W} {T₁ T₂ : LocLat G Qp LL O}
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution {T : LocLat G Qp LL O} (hF1 : F1 W) (hcr : IsCrys PD T.ρ) (hh M : ℕ)
    (hJ : ∀ τ : K →ₐ[Qp] LL, JumpsInV PD T.ρ τ (Set.Icc (-(hh : ℤ)) hh))
    (hM : hh < (PD.p - 1) * M) (C : Coord W I T) (c : ZMod n) (w : C.V) (j g sig : ℕ)
    (y z : ZMod n → C.V) (hρ : (latOf C).IsRho c j M g sig w y z)
    (hZ : (tot C y, tot C z) ∈ W.wachCocyclesDelta T) : HerrCocycleAtLetter W T M (c + (j : ZMod n)) ⟨_, hZ⟩ := by
  obtain ⟨τ, -, hy, -, hz⟩ := hρ
  have hzM := tot_sm C M z hz
  refine ⟨?_, ?_, hzM⟩
  · change (letE (c + (j : ZMod n)) : LetA O n) • tot C y = tot C y
    rw [hy, tot_single]
    exact C.t_letter _ _
  · change W.γD T W.gamK (tot C y) - tot C y ∈ mulSet W T (W.π₀ ^ M) (W.NΔ T)
    rw [((mem_Z1DΔ _ _).1 hZ).1]
    obtain ⟨x, hx, hxz⟩ := hzM
    obtain ⟨x', hx', hφ⟩ := ((hF1 hh M hM).1 T hcr hJ).1 x hx
    refine ⟨I.d I.Bs.q • x' - x, (W.NΔ T).sub_mem (d_smul_NΔ _ hx') hx, ?_⟩
    rw [hxz, hφ, smul_sub, I.d_q, mul_smul]
end Formalism.MainNotions.WachCoordinates.Br
