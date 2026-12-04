-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.typings_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:39:19.760841+00:00
-- url     : https://prove2.me/submissions/4eb5cd49-b1ed-49b3-a586-29e29dc84e28

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Theorems.hex_f9.hex_92.Thm_GlobalTheory_LatticeBetaCompare_detSpan_inter
import Theorems.hex_28.hex_f5.Thm_GlobalTheory_LatticeBetaCompare_absNorm_latIdeal
import Theorems.hex_fe.hex_9a.Thm_GlobalTheory_LatticeBetaCompare_idealAt_inter
import Theorems.hex_16.hex_63.Thm_GlobalTheory_LatticeBetaCompare_betaIs_iff
import Theorems.hex_a5.hex_01.Thm_GlobalTheory_LatticeBetaCompare_betaAbs_iff
import Theorems.hex_e4.hex_8e.Thm_GlobalTheory_LatticeBetaCompare_beta_iff
import Theorems.hex_fa.hex_80.Thm_GlobalTheory_LatticeBetaCompare_kPsiIn_iff
import Theorems.hex_3f.hex_7b.Thm_GlobalTheory_LatticeBetaCompare_betaH_eq
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_LatticeBetaCompare_betaH_congr
import Theorems.hex_3d.hex_54.Thm_GlobalTheory_LatticeBetaCompare_reflexLe_of_basis
import Theorems.hex_7e.hex_97.Thm_GlobalTheory_LatticeBetaCompare_reflexRoots_iff
import Theorems.hex_28.hex_ad.Thm_GlobalTheory_LatticeBetaCompare_selfDual_of_inGenus
import Theorems.hex_4a.hex_14.Thm_GlobalTheory_LatticeBetaCompare_betaExists_iff
import Theorems.hex_2b.hex_08.Thm_GlobalTheory_LatticeBetaCompare_beExists_of_betaExists
import Theorems.hex_56.hex_94.Thm_GlobalTheory_LatticeBetaCompare_beExists_iff
import Theorems.hex_e7.hex_53.Thm_GlobalTheory_GenusLatCompare_ln_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeBetaCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.GenusLatCompare
open scoped nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : Host E} (Dw : Datum H) {l : Level H} (c : Coeff l)
variable {Dw c}
variable (Dw c)
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
    (c : Coeff l) :
    (∀ (n : ℕ) (Λ : Lat E n),
      Submodule.span (𝓞 E) (detSet (toGen Λ).Ln) = latIdeal Λ • Submodule.span (𝓞 E) (detSet (toGen Λ).La) ∧
      ((toGen Λ).Ln.toAddSubgroup.addSubgroupOf (toGen Λ).La.toAddSubgroup).index = Ideal.absNorm (latIdeal Λ) ∧
      (∀ τ, idealAt c (toGen Λ).Ln τ =
        IsLocalization.coeSubmodule c.F ((latIdeal Λ).map (RingOfIntegers.mapRingHom (embF c τ))) *
          idealAt c (toGen Λ).La τ) ∧
      (∀ β, BetaIs (Dw := Dw) c (toGen Λ) β ↔
        ∃ b : 𝓞 c.F, (b : c.F) = β ∧ Ideal.span {b} = reflexIdeal Dw c (latIdeal Λ)) ∧
      (∀ β, BetaAbs (Dw := Dw) c (toGen Λ) β ↔
        ∀ s : c.F →+* ℂ, ‖s β‖ ^ 2 = (Ideal.absNorm (latIdeal Λ) : ℝ) ^ (Dw.p + Dw.q)) ∧
      (∀ β, (β ≠ 0 ∧ BetaIs (Dw := Dw) c (toGen Λ) β ∧ BetaAbs (Dw := Dw) c (toGen Λ) β) ↔ IsBeLat Dw c Λ β) ∧
      (∀ hK : ReflexLe Dw c, ∃ ζ : c.F, IsOfFinOrder ζ ∧ betaH (Dw := Dw) c (toGen Λ) = ζ * be hK Λ) ∧
      (∀ (n' : ℕ) (Λ' : Lat E n'), latIdeal Λ = latIdeal Λ' →
        betaH (Dw := Dw) c (toGen Λ) = betaH (Dw := Dw) c (toGen Λ')) ∧
      (Λ.InGenus → (toGen Λ).Unimod)) ∧
    (KPsiIn (Dw := Dw) c ↔ ReflexLe Dw c) ∧
    (KPsiIn (Dw := Dw) c ↔ ReflexRoots Dw c) ∧
    (ReflexBasis Dw c → KPsiIn (Dw := Dw) c) ∧
    (∀ n bad, BetaExists (Dw := Dw) c n bad ↔
      (ReflexLe Dw c → ∀ Λ : Lat E n, Λ.SelfDual → Λ.StdAt bad → ∃ β : c.F, IsBeLat Dw c Λ β)) ∧
    ((∀ n, BetaExists (Dw := Dw) c n 1) → BeExists Dw c) ∧
    (GenusIffSelfDual H → (BeExists Dw c ↔
      (ReflexBasis Dw c → ∀ (n bad : ℕ) (Λ : GenLat E n), Λ.Unimod → Λ.TrivAt bad →
        ∃ β : c.F, β ≠ 0 ∧ BetaIs (Dw := Dw) c Λ β ∧ BetaAbs (Dw := Dw) c Λ β))) :=
  ⟨fun _ Λ => ⟨by rw [ln_eq]; exact detSpan_inter Λ, by rw [ln_eq]; exact (absNorm_latIdeal Λ).symm,
      fun τ => by rw [ln_eq]; exact idealAt_inter c Λ τ, betaIs_iff Dw c Λ, betaAbs_iff Dw c Λ, beta_iff Dw c Λ,
      fun hK => betaH_eq Dw c hK Λ, fun _ _ h => betaH_congr Dw c h,
      fun h => (unimod_iff Λ).2 (selfDual_of_inGenus h)⟩,
    kPsiIn_iff Dw c, (kPsiIn_iff Dw c).trans (reflexRoots_iff Dw c).symm,
    fun h => (kPsiIn_iff Dw c).2 (reflexLe_of_basis Dw c h), betaExists_iff Dw c, beExists_of_betaExists Dw c,
    beExists_iff Dw c⟩
end GlobalTheory.LatticeBetaCompare
