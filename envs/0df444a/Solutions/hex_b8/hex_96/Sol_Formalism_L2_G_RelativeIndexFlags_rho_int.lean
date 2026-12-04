-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.rho_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:28:20.661358+00:00
-- url     : https://prove2.me/submissions/2bd697ab-e6cf-44ab-8437-8c0dcf4303b4

import Definitions.hex_6e.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RestGramW
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
import Definitions.hex_c7.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_ColSpanMulUnit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting
import Theorems.hex_8b.hex_1f.Thm_Formalism_MainNotions_G_LatticeSystems_la_frob
import Theorems.hex_71.hex_3c.Thm_Formalism_MainNotions_G_LatticeSystems_la_sigma_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp Formalism.MainNotions.G.LatticeSystems
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
  {G : GAtP p} {e : LL →+* G.Kf} {A : LocAt F E n G} {pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau}
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (v : Fin G.P.nV) (s : ℕ) (x : G.P.Qq v) (hx : x ∈ Set.range (algebraMap (G.P.W v) (G.P.Qq v))) :
    rho G v s x ∈ Set.range (algebraMap G.O G.Kf) := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨z, hz⟩ := la_sigma_pow (G.P.σ v) (la_frob G v) s y
  refine ⟨G.P.j v z, ?_⟩
  show _ = G.P.ι v ((G.P.σ v ^ s) (algebraMap (G.P.W v) (G.P.Qq v) y))
  rw [hz, (G.P.setting v).ι_comp]
end Formalism.L2.G.RelativeIndexFlags
