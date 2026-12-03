-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_CoboundaryOfGenerator_aux4__3fd5ee81a0c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T19:59:07.834552+00:00
-- url     : https://prove2.me/submissions/7ead052f-3396-4f60-9e5b-481f4c9fd4e1

import Mathlib
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryOfGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.CoboundaryOfGenerator.aux4
theorem _root_.solution.{u_1, u_2, u_3} :
    ∀ {R : Type u_3} [inst : CommRing R] {G : Type u_1} [inst_1 : Group G] [inst_2 : TopologicalSpace G] {M : Type u_2}
      [inst_3 : AddCommGroup M]
      [inst_4 :
        @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_3)]
      [inst_5 : TopologicalSpace M]
      [@ContinuousConstSMul R M inst_5
          (@SMulZeroClass.toSMul R M
            (@AddZero.toZero M
              (@AddZeroClass.toAddZero M
                (@AddMonoid.toAddZeroClass M
                  (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3))))))
            (@DistribSMul.toSMulZeroClass R M
              (@AddMonoid.toAddZeroClass M
                (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3))))
              (@DistribMulAction.toDistribSMul R M
                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3)))
                (@Module.toDistribMulAction R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))]
      (rho :
        @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
      (c : R) (f : G → M),
      @Membership.mem (G → M) (Set (G → M)) (@Set.instMembership (G → M))
          (@Set.ofPred (G → M) fun (f : G → M) ↦
            And (@Continuous G M inst_2 inst_5 f)
              (∀ (g h : G),
                @Eq M
                  (f
                    (@HMul.hMul G G G
                      (@instHMul G
                        (@MulOne.toMul G
                          (@MulOneClass.toMulOne G
                            (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))))
                      g h))
                  (@HAdd.hAdd M M M
                    (@instHAdd M
                      (@AddCommMagma.toAdd M
                        (@AddCommSemigroup.toAddCommMagma M
                          (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_3)))))
                    (f g)
                    (@DFunLike.coe
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                      M (fun (x : M) ↦ M)
                      (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                      (@DFunLike.coe
                        (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))
                          (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
                        G
                        (fun (x : G) ↦
                          @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                        (@MonoidHom.instFunLike G
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                          (@MulOneClass.toMulOne G
                            (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
                          (@MulOneClass.toMulOne
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                              inst_4)
                            (@MulZeroOneClass.toMulOneClass
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                                inst_4)
                              (@instMulZeroOneClassOfSemiring
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3)
                                  inst_4 inst_4)
                                (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
                        rho g)
                      (f h)))))
          f →
        And
          (@Continuous G M inst_2 inst_5
            (@HSMul.hSMul R (G → M) (G → M)
              (@instHSMul R (G → M)
                (@SMulZeroClass.toSMul R (G → M)
                  (@AddZero.toZero (G → M)
                    (@AddZeroClass.toAddZero (G → M)
                      (@AddMonoid.toAddZeroClass (G → M)
                        (@AddCommMonoid.toAddMonoid (G → M)
                          (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))))
                  (@DistribSMul.toSMulZeroClass R (G → M)
                    (@AddMonoid.toAddZeroClass (G → M)
                      (@AddCommMonoid.toAddMonoid (G → M)
                        (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))
                    (@DistribMulAction.toDistribSMul R (G → M)
                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                      (@AddCommMonoid.toAddMonoid (G → M)
                        (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))
                      (@Module.toDistribMulAction R (G → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                        (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))))
              c f))
          (∀ (g h : G),
            @Eq M
              (@HSMul.hSMul R (G → M) (G → M)
                (@instHSMul R (G → M)
                  (@SMulZeroClass.toSMul R (G → M)
                    (@AddZero.toZero (G → M)
                      (@AddZeroClass.toAddZero (G → M)
                        (@AddMonoid.toAddZeroClass (G → M)
                          (@AddCommMonoid.toAddMonoid (G → M)
                            (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))))
                    (@DistribSMul.toSMulZeroClass R (G → M)
                      (@AddMonoid.toAddZeroClass (G → M)
                        (@AddCommMonoid.toAddMonoid (G → M)
                          (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))
                      (@DistribMulAction.toDistribSMul R (G → M)
                        (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                        (@AddCommMonoid.toAddMonoid (G → M)
                          (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))
                        (@Module.toDistribMulAction R (G → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                          (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))))
                c f
                (@HMul.hMul G G G
                  (@instHMul G
                    (@MulOne.toMul G
                      (@MulOneClass.toMulOne G
                        (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))))
                  g h))
              (@HAdd.hAdd M M M
                (@instHAdd M
                  (@AddCommMagma.toAdd M
                    (@AddCommSemigroup.toAddCommMagma M
                      (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_3)))))
                (@HSMul.hSMul R (G → M) (G → M)
                  (@instHSMul R (G → M)
                    (@SMulZeroClass.toSMul R (G → M)
                      (@AddZero.toZero (G → M)
                        (@AddZeroClass.toAddZero (G → M)
                          (@AddMonoid.toAddZeroClass (G → M)
                            (@AddCommMonoid.toAddMonoid (G → M)
                              (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦
                                @AddCommGroup.toAddCommMonoid M inst_3)))))
                      (@DistribSMul.toSMulZeroClass R (G → M)
                        (@AddMonoid.toAddZeroClass (G → M)
                          (@AddCommMonoid.toAddMonoid (G → M)
                            (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))
                        (@DistribMulAction.toDistribSMul R (G → M)
                          (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@AddCommMonoid.toAddMonoid (G → M)
                            (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))
                          (@Module.toDistribMulAction R (G → M)
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                            (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))))
                  c f g)
                (@DFunLike.coe
                  (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@RingHom.id R
                      (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                    M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                  M (fun (x : M) ↦ M)
                  (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) (@AddCommGroup.toAddCommMonoid M inst_3)
                    (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4
                    (@RingHom.id R
                      (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                  (@DFunLike.coe
                    (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3)
                      inst_4)
                    G
                    (fun (x : G) ↦
                      @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                    (@MonoidHom.instFunLike G
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                      (@MulOneClass.toMulOne G
                        (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
                      (@MulOneClass.toMulOne
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                          inst_4)
                        (@MulZeroOneClass.toMulOneClass
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                          (@instMulZeroOneClassOfSemiring
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                              inst_4)
                            (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
                    rho g)
                  (@HSMul.hSMul R (G → M) (G → M)
                    (@instHSMul R (G → M)
                      (@SMulZeroClass.toSMul R (G → M)
                        (@AddZero.toZero (G → M)
                          (@AddZeroClass.toAddZero (G → M)
                            (@AddMonoid.toAddZeroClass (G → M)
                              (@AddCommMonoid.toAddMonoid (G → M)
                                (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦
                                  @AddCommGroup.toAddCommMonoid M inst_3)))))
                        (@DistribSMul.toSMulZeroClass R (G → M)
                          (@AddMonoid.toAddZeroClass (G → M)
                            (@AddCommMonoid.toAddMonoid (G → M)
                              (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))
                          (@DistribMulAction.toDistribSMul R (G → M)
                            (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@AddCommMonoid.toAddMonoid (G → M)
                              (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))
                            (@Module.toDistribMulAction R (G → M)
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                              (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))))
                    c f h)))) := by
  intro R _ G _ _ M _ _ _ _ rho c f hf
  obtain ⟨hc, hf⟩ := hf
  refine ⟨hc.const_smul c, fun g h => ?_⟩
  simp only [Pi.smul_apply, hf g h, map_smul, smul_add]
end UpperTheory.Reformulated.B.CoboundaryOfGenerator.aux4
