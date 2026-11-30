-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.kum_add_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:41.436262+00:00
-- url     : https://prove2.me/submissions/90b48cb2-1416-4fde-8b85-898d418dd9fa

import Definitions.hex_ca.hex_db.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassSpecificationOfExistenceNaturali
import Definitions.hex_b1.hex_4f.Def_Development_EtaleCohomology_TateTwists_KumAddPf
import Theorems.hex_46.hex_81.Thm_LateralTheory_EtaleFoundations_kum_spec_of_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (he : kum_exists) (hu : kum_uniq) (hm : kum_mul_coc) (hp : kum_pow_coc) : kum_add := by
  intro q _ X u v hq
  obtain ⟨γu, eu, ku⟩ := kum_spec_of_exists he q X u hq
  obtain ⟨γv, ev', kv⟩ := kum_spec_of_exists he q X v hq
  obtain ⟨γuv, euv, kuv⟩ := kum_spec_of_exists he q X (u * v) hq
  obtain ⟨γp, epw, kpw⟩ := kum_spec_of_exists he q X (u ^ q) hq
  refine ⟨?_, ?_⟩
  · obtain ⟨γ, hγ, hsum⟩ := hm q X u v hq γu γv ku kv
    rw [← euv, ← eu, ← ev', ← hsum]
    exact hu q X (u * v) hq γuv γ kuv hγ
  · obtain ⟨γ, hγ, h0⟩ := hp q X u hq
    rw [← epw, ← h0]
    exact hu q X (u ^ q) hq γp γ kpw hγ
end LateralTheory.EtaleFoundations
