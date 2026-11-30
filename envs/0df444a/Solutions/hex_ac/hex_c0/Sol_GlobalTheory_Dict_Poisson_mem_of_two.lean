-- Prove2me | solution 1 for GlobalTheory.Dict.Poisson.mem_of_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:27:38.748215+00:00
-- url     : https://prove2.me/submissions/763031d4-afb8-46e4-80c3-db2aead9b59b

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Poisson
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW.TensVac GlobalTheory.SW.TensLat GlobalTheory.SW.Base
open scoped ComplexConjugate Real Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ}
variable {M N s : ℕ} {Λ : Lt E n} {L : Lt E r} {P Q : Ideal (𝓞 E)}
omit [IsCMField E]
namespace GlobalTheory.Dict.Poisson
theorem _root_.solution (hM : Odd M) (hsM : s.Coprime M) (hMQ : (M : 𝓞 E) ∈ Q) (hc : Q ⊔ P = ⊤) {j : ℕ}
    {z : Fin r → E} (ha : ∀ t ∈ Q ^ j, t • z ∈ P • L) {b : 𝓞 E}
    (hb2 : ((2 * s : ℕ) : E) • b • z ∈ L) : b • z ∈ P • L := by
  have hQP : Q ^ j ⊔ P = ⊤ := by
    have h := (Ideal.isCoprime_iff_sup_eq.2 hc).pow_left (m := j)
    exact Ideal.isCoprime_iff_sup_eq.1 h
  have hQbz : ∀ t ∈ Q ^ j, t • (b • z) ∈ P • L := fun t ht => by
    rw [smul_comm]; exact Submodule.smul_mem _ b (ha t ht)
  have hQw : ∀ t ∈ Q ^ j, t • (((2 * s : ℕ) : E) • b • z) ∈ P • L := fun t ht => by
    rw [smul_comm, Nat.cast_smul_eq_nsmul]; exact nsmul_mem (hQbz t ht) _
  have hwP : ((2 * s : ℕ) : E) • b • z ∈ P • L := by
    have h1 : (1 : 𝓞 E) ∈ Q ^ j ⊔ P := by rw [hQP]; exact Submodule.mem_top
    obtain ⟨q, hq, p, hp, hqp⟩ := Submodule.mem_sup.1 h1
    have e : ((2 * s : ℕ) : E) • b • z = q • (((2 * s : ℕ) : E) • b • z) + p • (((2 * s : ℕ) : E) • b • z) := by
      rw [← add_smul, hqp, one_smul]
    rw [e]; exact add_mem (hQw q hq) (Submodule.smul_mem_smul hp hb2)
  have hcop : Nat.Coprime (2 * s) (M ^ j) :=
    Nat.Coprime.pow_right j (Nat.Coprime.mul_left (Nat.coprime_two_left.2 hM) hsM)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hMj : (M : 𝓞 E) ^ j ∈ Q ^ j := Ideal.pow_mem_pow hMQ j
  have e : b • z = u • (((2 * s : ℕ) : E) • b • z) + v • (((M : 𝓞 E) ^ j) • (b • z)) := by
    rw [← algebraMap_smul E ((M : 𝓞 E) ^ j) (b • z), ← Int.cast_smul_eq_zsmul E,
      ← Int.cast_smul_eq_zsmul E, smul_smul, smul_smul, ← add_smul]
    have h : (u : E) * ((2 * s : ℕ) : E) + (v : E) * algebraMap (𝓞 E) E ((M : 𝓞 E) ^ j) = 1 := by
      rw [map_pow, map_natCast]; exact_mod_cast huv
    rw [h, one_smul]
  rw [e]; exact add_mem (zsmul_mem hwP u) (zsmul_mem (hQbz _ hMj) v)
end GlobalTheory.Dict.Poisson
