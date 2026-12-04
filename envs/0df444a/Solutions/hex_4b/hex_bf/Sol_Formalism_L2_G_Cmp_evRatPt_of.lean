-- Prove2me | solution 1 for Formalism.L2.G.Cmp.evRatPt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:48:33.859597+00:00
-- url     : https://prove2.me/submissions/cd36ae89-08d0-46cd-b71a-6ad3f38ce43e

import Definitions.hex_f7.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValUniqOf
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_2f.hex_f4.Thm_Formalism_L2_G_Cmp_evC_blk
import Theorems.hex_f7.hex_b0.Thm_Formalism_L2_G_Cmp_unit_of_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
variable (S : StepLevel F E σ J T f bad) (emb : Tau → E →+* ℂ) (embLL : LL →+* ℂ)
  (G : GAtP p) (A : LocAt F E n G) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
  {V cls : Type} [AddCommGroup V] [Module LL V] (embV : V →ₛₗ[embLL] (cls → Frames (gramC J emb) → ℂ))
  (yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F))
variable {S emb embLL G A pos embV yc}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (tE : Tau → E →+* LL) (htE : ∀ τ x, embLL (tE τ x) = emb τ x)
    (hBs : cT (σ : E →+* E) A.B.1 * J * A.B.1 = 1) (h1 : EvRatRep emb embLL G A pos embV)
    (h2 : ChiRatAll S embLL) (h3 : VtupStab G A pos tE (σ := σ) (J := J)) : EvRatPt S emb embLL G A pos embV := by
  intro x c γ hγ κ
  obtain ⟨Qc, hQcV, hQc⟩ := h1 x c
  obtain ⟨r, hr⟩ := h2 κ
  refine ⟨r • natActR G.P LL (blkLL A σ tE pos γ) Qc, Submodule.smul_mem _ r (h3 γ hγ Qc hQcV), fun z z' hz => ?_⟩
  have hb := evC_blk A tE pos emb embLL htE γ (unit_of_std A.B γ hBs hγ) (gramC J emb) z' z hz Qc
  rw [map_smul' embLL r, map_smul, Pi.smul_apply, hb, hQc, hr, smul_eq_mul]
end Formalism.L2.G.Cmp
