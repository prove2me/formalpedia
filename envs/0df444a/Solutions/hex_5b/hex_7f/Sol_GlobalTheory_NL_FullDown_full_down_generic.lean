-- Prove2me | solution 1 for GlobalTheory.NL.FullDown.full_down_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:49:47.78288+00:00
-- url     : https://prove2.me/submissions/8b1a7ed2-dc58-4b7a-9c1e-07b4f60e6daf

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescends
import Theorems.hex_95.hex_d4.Thm_GlobalTheory_NL_FullDown_conv_one
import Theorems.hex_7b.hex_1b.Thm_GlobalTheory_NL_FullDown_conv_latSpan
import Theorems.hex_b7.hex_48.Thm_GlobalTheory_NL_FullDown_map_conv
import Theorems.hex_fe.hex_cc.Thm_GlobalTheory_NL_FullDown_full_of_conv
import Theorems.hex_5a.hex_a7.Thm_GlobalTheory_NL_FullDown_p_ne
import Theorems.hex_c4.hex_23.Thm_GlobalTheory_NL_FullDown_phi_inj
import Theorems.hex_d5.hex_f6.Thm_GlobalTheory_NL_FullDown_phi_mem
import Theorems.hex_d6.hex_b8.Thm_GlobalTheory_NL_FullDown_lev_Q_ne__d6b861
import Theorems.hex_90.hex_b1.Thm_GlobalTheory_NL_FullDown_wachExpansion_smul_compatible
import Theorems.hex_ec.hex_9a.Thm_GlobalTheory_NL_FullDown_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FullDown
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
namespace GlobalTheory.NL.FullDown
theorem _root_.solution (W : LocWach PD LL O v n) {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
    (C : CmpTie W E ιdR p1 tS zS) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (i : ZMod n) (ζ : LL)
    (hζ : ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j))
    (hF : Full (DcrisL PD T.ρ (W.emb i)) (latSpan (LL := LL) fun x => C.levB T i ζ x)) :
    Full (DcrisL PD T.ρ (W.emb (i - 1))) (latSpan (LL := LL) fun x => C.levB T (i - 1) (ζ ^ PD.p) x) := by
  have hp := p_ne W
  have hs : ∀ x, Bd (C.levB T i ζ x) := C.levB_supp T i ζ
  have hs' : ∀ x, Bd (C.levB T (i - 1) (ζ ^ PD.p) x) := C.levB_supp T _ _
  have hΛ := map_conv (fun x => C.levB T (i - 1) (ζ ^ PD.p) x) hs' hp (φVB PD (LL := LL) (V := T.V))
  have he := wachExpansion_smul_compatible W T i ζ (fun x => C.levB T i ζ x) hs (C.levN_eq T i ζ)
  obtain ⟨k, hk⟩ := pow_mem W T (C.levB T i ζ) (W.lev i ζ) he _ hΛ (fun x m hx => by
    have : C.levB T i ζ ⟨_, hx⟩ = conv (W.lev i ζ (W.Q ^ m))
        (Tw (PD.p : LL) (φVB PD (LL := LL) (V := T.V)) (C.levB T (i - 1) (ζ ^ PD.p) x)) :=
      funext fun k => C.levB_φ T hT i ζ hζ x m hx k
    rw [this]
    exact hΛ _ _ ⟨_, Submodule.subset_span ⟨1, x, (conv_one _).symm⟩, rfl⟩)
  refine full_of_conv hp _ (phi_inj T) _ _ (phi_mem W T i) _ _ (W.lev i ζ (W.Q ^ k)) ?_ ?_ hF
  · rw [map_pow]
    exact pow_ne_zero _ (lev_Q_ne W C.lev_φ _ i ζ hζ)
  · intro f hf
    refine (conv_latSpan _ hs _ _ (fun e x => hΛ _ _ ?_) f hf).2
    rw [← he]
    exact hk x
end GlobalTheory.NL.FullDown
