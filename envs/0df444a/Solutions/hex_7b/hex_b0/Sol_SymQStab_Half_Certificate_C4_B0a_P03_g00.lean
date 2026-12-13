-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:13:18.645372+00:00
-- url     : https://prove2.me/submissions/b4fd4064-d6c9-4604-8110-2e1263ebb475

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0a_sub_52_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35881907 35881907) (.lf 40099888 40487916)) (.spT (.lf 35736510 35736510) (.lf 39963095 40351123))) (.spC (.spT (.lf 35596340 35596340) (.lf 39826796 40214825)) (.spT (.lf 35461160 35461160) (.lf 39710287 40078897)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_52_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35330744 35330744) (.lf 39574809 39962610)) (.spT (.lf 35204882 35204882) (.lf 39478285 39846782))) (.spC (.spT (.lf 35083373 35083373) (.lf 39343603 39731291)) (.spT (.lf 34966031 34966031) (.lf 39266835 39616139)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_52_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34852678 34852678) (.lf 39153219 39503161)) (.spT (.lf 34743147 34743147) (.lf 39038624 39407665))) (.spC (.spT (.lf 34637279 34637279) (.lf 38943593 39312541)) (.spT (.lf 34534925 34534925) (.lf 38867569 39217510)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_52_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34435942 34435942) (.lf 38773091 39123254)) (.spT (.lf 34340197 34340197) (.lf 38678522 39028686))) (.spC (.spT (.lf 34247561 34247561) (.lf 38584322 38934485)) (.spT (.lf 34157915 34157915) (.lf 38509035 38859199)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_52_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34071142 34071142) (.lf 43145547 43145547)) (.spT (.lf 33987135 33987135) (.lf 43076614 43076614))) (.spC (.spT (.lf 33905790 33905790) (.lf 43010261 43010261)) (.spT (.lf 33827007 33827007) (.lf 42946390 42946390)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_52_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33750693 33750693) (.lf 42884910 42884910)) (.spT (.lf 33676758 33676758) (.lf 42825732 42825732))) (.spC (.spT (.lf 33605118 33605118) (.lf 42768771 42768771)) (.spT (.lf 33535690 33535690) (.lf 42713949 42713949)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_52_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33468398 33468398) (.lf 42661188 42661188)) (.spT (.lf 33403168 33403168) (.lf 42610415 42610415))) (.spC (.spT (.lf 33339928 33339928) (.lf 42561562 42561562)) (.spT (.lf 33278611 33278611) (.lf 42514561 42514561)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_52_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33219153 33219153) (.lf 42469349 42469349)) (.spT (.lf 33161492 33161492) (.lf 42425865 42425865))) (.spC (.spT (.lf 33105569 33105569) (.lf 42384052 42384052)) (.spT (.lf 33051327 33051327) (.lf 42343853 42343853)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_52 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 35881907 35881907) (.lf 40099888 40487916)) (.spT (.lf 35736510 35736510) (.lf 39963095 40351123))) (.spC (.spT (.lf 35596340 35596340) (.lf 39826796 40214825)) (.spT (.lf 35461160 35461160) (.lf 39710287 40078897)))) (.spC (.spC (.spT (.lf 35330744 35330744) (.lf 39574809 39962610)) (.spT (.lf 35204882 35204882) (.lf 39478285 39846782))) (.spC (.spT (.lf 35083373 35083373) (.lf 39343603 39731291)) (.spT (.lf 34966031 34966031) (.lf 39266835 39616139))))) (.spC (.spC (.spC (.spT (.lf 34852678 34852678) (.lf 39153219 39503161)) (.spT (.lf 34743147 34743147) (.lf 39038624 39407665))) (.spC (.spT (.lf 34637279 34637279) (.lf 38943593 39312541)) (.spT (.lf 34534925 34534925) (.lf 38867569 39217510)))) (.spC (.spC (.spT (.lf 34435942 34435942) (.lf 38773091 39123254)) (.spT (.lf 34340197 34340197) (.lf 38678522 39028686))) (.spC (.spT (.lf 34247561 34247561) (.lf 38584322 38934485)) (.spT (.lf 34157915 34157915) (.lf 38509035 38859199)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34071142 34071142) (.lf 43145547 43145547)) (.spT (.lf 33987135 33987135) (.lf 43076614 43076614))) (.spC (.spT (.lf 33905790 33905790) (.lf 43010261 43010261)) (.spT (.lf 33827007 33827007) (.lf 42946390 42946390)))) (.spC (.spC (.spT (.lf 33750693 33750693) (.lf 42884910 42884910)) (.spT (.lf 33676758 33676758) (.lf 42825732 42825732))) (.spC (.spT (.lf 33605118 33605118) (.lf 42768771 42768771)) (.spT (.lf 33535690 33535690) (.lf 42713949 42713949))))) (.spC (.spC (.spC (.spT (.lf 33468398 33468398) (.lf 42661188 42661188)) (.spT (.lf 33403168 33403168) (.lf 42610415 42610415))) (.spC (.spT (.lf 33339928 33339928) (.lf 42561562 42561562)) (.spT (.lf 33278611 33278611) (.lf 42514561 42514561)))) (.spC (.spC (.spT (.lf 33219153 33219153) (.lf 42469349 42469349)) (.spT (.lf 33161492 33161492) (.lf 42425865 42425865))) (.spC (.spT (.lf 33105569 33105569) (.lf 42384052 42384052)) (.spT (.lf 33051327 33051327) (.lf 42343853 42343853))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B0a_sub_52_p0 c4_B0a_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B0a_sub_52_p2 c4_B0a_sub_52_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) c4_B0a_sub_52_p4 c4_B0a_sub_52_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) c4_B0a_sub_52_p6 c4_B0a_sub_52_p7)))

private theorem c4_B0a_sub_53_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32998712 32998712) (.lf 42305216 42305216)) (.spT (.lf 32947672 32947672) (.lf 42268089 42268089))) (.spC (.spT (.lf 32898157 32898157) (.lf 42232424 42232424)) (.spT (.lf 32850120 32850120) (.lf 42198174 42198174)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_53_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32803514 32803514) (.lf 42165293 42165293)) (.spT (.lf 32758296 32758296) (.lf 42133739 42133739))) (.spC (.spT (.lf 32714424 32714424) (.lf 42103471 42103471)) (.spT (.lf 32671857 32671857) (.lf 42074449 42074449)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_53_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32630555 32630555) (.lf 42046634 42046634)) (.spT (.lf 32590482 32590482) (.lf 42019990 42019990))) (.spC (.spT (.lf 32551601 32551601) (.lf 41994481 41994481)) (.spT (.lf 32513879 32513879) (.lf 41970074 41970074)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_53_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 32477280 32477280) (.lf 41946737 41946737)) (.spT (.lf 32441774 32441774) (.lf 41924437 41924437))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_53_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 32407329 32407329) (.lf 41903145 41903145)) (.spT (.spC (.lf 32282518 32504702) (.lf 32282518 32504702)) (.lf 41882831 41882831))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_53 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 32998712 32998712) (.lf 42305216 42305216)) (.spT (.lf 32947672 32947672) (.lf 42268089 42268089))) (.spC (.spT (.lf 32898157 32898157) (.lf 42232424 42232424)) (.spT (.lf 32850120 32850120) (.lf 42198174 42198174)))) (.spC (.spC (.spT (.lf 32803514 32803514) (.lf 42165293 42165293)) (.spT (.lf 32758296 32758296) (.lf 42133739 42133739))) (.spC (.spT (.lf 32714424 32714424) (.lf 42103471 42103471)) (.spT (.lf 32671857 32671857) (.lf 42074449 42074449))))) (.spC (.spC (.spC (.spT (.lf 32630555 32630555) (.lf 42046634 42046634)) (.spT (.lf 32590482 32590482) (.lf 42019990 42019990))) (.spC (.spT (.lf 32551601 32551601) (.lf 41994481 41994481)) (.spT (.lf 32513879 32513879) (.lf 41970074 41970074)))) (.spC (.spC (.spT (.lf 32477280 32477280) (.lf 41946737 41946737)) (.spT (.lf 32441774 32441774) (.lf 41924437 41924437))) (.spC (.spT (.lf 32407329 32407329) (.lf 41903145 41903145)) (.spT (.spC (.lf 32282518 32504702) (.lf 32282518 32504702)) (.lf 41882831 41882831)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B0a_sub_53_p0 c4_B0a_sub_53_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B0a_sub_53_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) c4_B0a_sub_53_p3 c4_B0a_sub_53_p4)))

private theorem c4_B0a_sub_54_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 32194828 32417046) (.lf 41863467 41863467)) (.spT (.spC (.lf 32163403 32385692) (.lf 32163403 32385692)) (.lf 41845027 41845027))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 32147690 32370015) (.lf 32147690 32370015)) (.lf 41827484 41827484)) (.spT (.spC (.lf 32132001 32354360) (.spT (.lf 29851762 29851762) (.lf 32132001 32354360))) (.lf 41810814 41810814))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29835823 29835823) (.lf 32116342 32338737)) (.spT (.lf 29820107 29820107) (.lf 32100660 32323055))) (.lf 41794991 41794991)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29804611 29804611) (.lf 32084994 32307459)) (.spT (.lf 29789331 29789331) (.lf 32069327 32291792))) (.lf 41779993 41779993)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29774267 29774267) (.lf 32069335 32291835)) (.spT (.lf 29759413 29759413) (.lf 32053676 32276176))) (.lf 41765798 41765798)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29744768 29744768) (.lf 32038025 32260560)) (.spT (.lf 29730329 29730329) (.lf 32022373 32244909))) (.lf 41752382 41752382)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29716094 29716094) (.lf 32006745 32229307)) (.spT (.lf 29702058 29702058) (.lf 32006745 32213663))) (.lf 41739726 41739726)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29688221 29688221) (.lf 31981791 32204388)) (.spT (.lf 29674579 29674579) (.lf 31981791 32188787))) (.lf 41727809 41727809)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29661131 29661131) (.lf 31970878 32177882)) (.spT (.lf 29647872 29647872) (.lf 31955268 32162271))) (.lf 41716612 41716612)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29634802 29634802) (.lf 31934989 32157638)) (.spT (.lf 29621917 29621917) (.lf 31934989 32142052))) (.lf 41706115 41706115)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29609216 29609216) (.lf 31919403 32139714)) (.spT (.lf 29596696 29596696) (.lf 31903817 32124129))) (.lf 41696300 41696300)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29584355 29584355) (.lf 31903825 32108586)) (.spT (.lf 29572190 29572190) (.lf 31888247 32108586))) (.lf 41687149 41687149)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p12 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29560199 29560199) (.lf 31872684 32093050)) (.spT (.lf 29548381 29548381) (.lf 31872684 32077480))) (.lf 41678646 41678646)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_54_p13 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 29536733 29536733) (.lf 31857121 32077515)) (.spT (.lf 29525253 29525253) (.lf 31841558 32061952))) (.lf 41670773 41670773)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_54 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 32194828 32417046) (.lf 41863467 41863467)) (.spT (.spC (.lf 32163403 32385692) (.lf 32163403 32385692)) (.lf 41845027 41845027))) (.spC (.spT (.spC (.lf 32147690 32370015) (.lf 32147690 32370015)) (.lf 41827484 41827484)) (.spT (.spC (.lf 32132001 32354360) (.spT (.lf 29851762 29851762) (.lf 32132001 32354360))) (.lf 41810814 41810814)))) (.spC (.spC (.spT (.spC (.spT (.lf 29835823 29835823) (.lf 32116342 32338737)) (.spT (.lf 29820107 29820107) (.lf 32100660 32323055))) (.lf 41794991 41794991)) (.spT (.spC (.spT (.lf 29804611 29804611) (.lf 32084994 32307459)) (.spT (.lf 29789331 29789331) (.lf 32069327 32291792))) (.lf 41779993 41779993))) (.spC (.spT (.spC (.spT (.lf 29774267 29774267) (.lf 32069335 32291835)) (.spT (.lf 29759413 29759413) (.lf 32053676 32276176))) (.lf 41765798 41765798)) (.spT (.spC (.spT (.lf 29744768 29744768) (.lf 32038025 32260560)) (.spT (.lf 29730329 29730329) (.lf 32022373 32244909))) (.lf 41752382 41752382))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 29716094 29716094) (.lf 32006745 32229307)) (.spT (.lf 29702058 29702058) (.lf 32006745 32213663))) (.lf 41739726 41739726)) (.spT (.spC (.spT (.lf 29688221 29688221) (.lf 31981791 32204388)) (.spT (.lf 29674579 29674579) (.lf 31981791 32188787))) (.lf 41727809 41727809))) (.spC (.spT (.spC (.spT (.lf 29661131 29661131) (.lf 31970878 32177882)) (.spT (.lf 29647872 29647872) (.lf 31955268 32162271))) (.lf 41716612 41716612)) (.spT (.spC (.spT (.lf 29634802 29634802) (.lf 31934989 32157638)) (.spT (.lf 29621917 29621917) (.lf 31934989 32142052))) (.lf 41706115 41706115)))) (.spC (.spC (.spT (.spC (.spT (.lf 29609216 29609216) (.lf 31919403 32139714)) (.spT (.lf 29596696 29596696) (.lf 31903817 32124129))) (.lf 41696300 41696300)) (.spT (.spC (.spT (.lf 29584355 29584355) (.lf 31903825 32108586)) (.spT (.lf 29572190 29572190) (.lf 31888247 32108586))) (.lf 41687149 41687149))) (.spC (.spT (.spC (.spT (.lf 29560199 29560199) (.lf 31872684 32093050)) (.spT (.lf 29548381 29548381) (.lf 31872684 32077480))) (.lf 41678646 41678646)) (.spT (.spC (.spT (.lf 29536733 29536733) (.lf 31857121 32077515)) (.spT (.lf 29525253 29525253) (.lf 31841558 32061952))) (.lf 41670773 41670773)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) c4_B0a_sub_54_p0 c4_B0a_sub_54_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B0a_sub_54_p2 c4_B0a_sub_54_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B0a_sub_54_p4 c4_B0a_sub_54_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) c4_B0a_sub_54_p6 c4_B0a_sub_54_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) c4_B0a_sub_54_p8 c4_B0a_sub_54_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) c4_B0a_sub_54_p10 c4_B0a_sub_54_p11) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) c4_B0a_sub_54_p12 c4_B0a_sub_54_p13))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 35881907 35881907) (.lf 40099888 40487916)) (.spT (.lf 35736510 35736510) (.lf 39963095 40351123))) (.spC (.spT (.lf 35596340 35596340) (.lf 39826796 40214825)) (.spT (.lf 35461160 35461160) (.lf 39710287 40078897)))) (.spC (.spC (.spT (.lf 35330744 35330744) (.lf 39574809 39962610)) (.spT (.lf 35204882 35204882) (.lf 39478285 39846782))) (.spC (.spT (.lf 35083373 35083373) (.lf 39343603 39731291)) (.spT (.lf 34966031 34966031) (.lf 39266835 39616139))))) (.spC (.spC (.spC (.spT (.lf 34852678 34852678) (.lf 39153219 39503161)) (.spT (.lf 34743147 34743147) (.lf 39038624 39407665))) (.spC (.spT (.lf 34637279 34637279) (.lf 38943593 39312541)) (.spT (.lf 34534925 34534925) (.lf 38867569 39217510)))) (.spC (.spC (.spT (.lf 34435942 34435942) (.lf 38773091 39123254)) (.spT (.lf 34340197 34340197) (.lf 38678522 39028686))) (.spC (.spT (.lf 34247561 34247561) (.lf 38584322 38934485)) (.spT (.lf 34157915 34157915) (.lf 38509035 38859199)))))) (.spC (.spC (.spC (.spC (.spT (.lf 34071142 34071142) (.lf 43145547 43145547)) (.spT (.lf 33987135 33987135) (.lf 43076614 43076614))) (.spC (.spT (.lf 33905790 33905790) (.lf 43010261 43010261)) (.spT (.lf 33827007 33827007) (.lf 42946390 42946390)))) (.spC (.spC (.spT (.lf 33750693 33750693) (.lf 42884910 42884910)) (.spT (.lf 33676758 33676758) (.lf 42825732 42825732))) (.spC (.spT (.lf 33605118 33605118) (.lf 42768771 42768771)) (.spT (.lf 33535690 33535690) (.lf 42713949 42713949))))) (.spC (.spC (.spC (.spT (.lf 33468398 33468398) (.lf 42661188 42661188)) (.spT (.lf 33403168 33403168) (.lf 42610415 42610415))) (.spC (.spT (.lf 33339928 33339928) (.lf 42561562 42561562)) (.spT (.lf 33278611 33278611) (.lf 42514561 42514561)))) (.spC (.spC (.spT (.lf 33219153 33219153) (.lf 42469349 42469349)) (.spT (.lf 33161492 33161492) (.lf 42425865 42425865))) (.spC (.spT (.lf 33105569 33105569) (.lf 42384052 42384052)) (.spT (.lf 33051327 33051327) (.lf 42343853 42343853))))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 32998712 32998712) (.lf 42305216 42305216)) (.spT (.lf 32947672 32947672) (.lf 42268089 42268089))) (.spC (.spT (.lf 32898157 32898157) (.lf 42232424 42232424)) (.spT (.lf 32850120 32850120) (.lf 42198174 42198174)))) (.spC (.spC (.spT (.lf 32803514 32803514) (.lf 42165293 42165293)) (.spT (.lf 32758296 32758296) (.lf 42133739 42133739))) (.spC (.spT (.lf 32714424 32714424) (.lf 42103471 42103471)) (.spT (.lf 32671857 32671857) (.lf 42074449 42074449))))) (.spC (.spC (.spC (.spT (.lf 32630555 32630555) (.lf 42046634 42046634)) (.spT (.lf 32590482 32590482) (.lf 42019990 42019990))) (.spC (.spT (.lf 32551601 32551601) (.lf 41994481 41994481)) (.spT (.lf 32513879 32513879) (.lf 41970074 41970074)))) (.spC (.spC (.spT (.lf 32477280 32477280) (.lf 41946737 41946737)) (.spT (.lf 32441774 32441774) (.lf 41924437 41924437))) (.spC (.spT (.lf 32407329 32407329) (.lf 41903145 41903145)) (.spT (.spC (.lf 32282518 32504702) (.lf 32282518 32504702)) (.lf 41882831 41882831)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 32194828 32417046) (.lf 41863467 41863467)) (.spT (.spC (.lf 32163403 32385692) (.lf 32163403 32385692)) (.lf 41845027 41845027))) (.spC (.spT (.spC (.lf 32147690 32370015) (.lf 32147690 32370015)) (.lf 41827484 41827484)) (.spT (.spC (.lf 32132001 32354360) (.spT (.lf 29851762 29851762) (.lf 32132001 32354360))) (.lf 41810814 41810814)))) (.spC (.spC (.spT (.spC (.spT (.lf 29835823 29835823) (.lf 32116342 32338737)) (.spT (.lf 29820107 29820107) (.lf 32100660 32323055))) (.lf 41794991 41794991)) (.spT (.spC (.spT (.lf 29804611 29804611) (.lf 32084994 32307459)) (.spT (.lf 29789331 29789331) (.lf 32069327 32291792))) (.lf 41779993 41779993))) (.spC (.spT (.spC (.spT (.lf 29774267 29774267) (.lf 32069335 32291835)) (.spT (.lf 29759413 29759413) (.lf 32053676 32276176))) (.lf 41765798 41765798)) (.spT (.spC (.spT (.lf 29744768 29744768) (.lf 32038025 32260560)) (.spT (.lf 29730329 29730329) (.lf 32022373 32244909))) (.lf 41752382 41752382))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 29716094 29716094) (.lf 32006745 32229307)) (.spT (.lf 29702058 29702058) (.lf 32006745 32213663))) (.lf 41739726 41739726)) (.spT (.spC (.spT (.lf 29688221 29688221) (.lf 31981791 32204388)) (.spT (.lf 29674579 29674579) (.lf 31981791 32188787))) (.lf 41727809 41727809))) (.spC (.spT (.spC (.spT (.lf 29661131 29661131) (.lf 31970878 32177882)) (.spT (.lf 29647872 29647872) (.lf 31955268 32162271))) (.lf 41716612 41716612)) (.spT (.spC (.spT (.lf 29634802 29634802) (.lf 31934989 32157638)) (.spT (.lf 29621917 29621917) (.lf 31934989 32142052))) (.lf 41706115 41706115)))) (.spC (.spC (.spT (.spC (.spT (.lf 29609216 29609216) (.lf 31919403 32139714)) (.spT (.lf 29596696 29596696) (.lf 31903817 32124129))) (.lf 41696300 41696300)) (.spT (.spC (.spT (.lf 29584355 29584355) (.lf 31903825 32108586)) (.spT (.lf 29572190 29572190) (.lf 31888247 32108586))) (.lf 41687149 41687149))) (.spC (.spT (.spC (.spT (.lf 29560199 29560199) (.lf 31872684 32093050)) (.spT (.lf 29548381 29548381) (.lf 31872684 32077480))) (.lf 41678646 41678646)) (.spT (.spC (.spT (.lf 29536733 29536733) (.lf 31857121 32077515)) (.spT (.lf 29525253 29525253) (.lf 31841558 32061952))) (.lf 41670773 41670773)))))) = true) :=
  ⟨c4_B0a_sub_52, c4_B0a_sub_53, c4_B0a_sub_54⟩
